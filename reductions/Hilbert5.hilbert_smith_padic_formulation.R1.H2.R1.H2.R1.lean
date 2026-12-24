import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

/-!
# Chart-localized free-orbit embedding into `ℝ^n` and dyadic (`p = 2`) vs. odd-prime (`p ≥ 3`) split for `Hilbert5.hilbert_smith_padic_formulation.R1.H2.R1.H2`

Given a continuous faithful `ℤ_[p]`-action on a connected Hausdorff second-countable `n`-manifold
`Y` (`n ≥ 4`) with a free point `y : Y` (`∀ g : ℤ_[p], g +ᵥ y = y → g = 0`), we prove
unconditionally:
1. **Open-subgroup chart localization** (`exists_pow_orbit_in_chart`): since `z ↦ z +ᵥ y` is
   continuous and maps `0` into the open chart domain `(chartAt (EuclideanSpace ℝ (Fin n)) y).source`,
   there exists `k : ℕ` such that the entire `p ^ k * ℤ_[p]`-orbit of `y` lies inside
   `(chartAt (EuclideanSpace ℝ (Fin n)) y).source`.
2. **Faithful free restriction & Euclidean embedding** (`free_chart_orbit_isEmbedding`):
   restricting along `z ↦ (p : ℤ_[p]) ^ k * z` preserves continuity, faithfulness, and freeness
   at `y`, and composing the restricted orbit with `chartAt (EuclideanSpace ℝ (Fin n)) y` yields a
   topological embedding (`Topology.IsEmbedding`) of the compact Cantor group `ℤ_[p]` directly into
   `EuclideanSpace ℝ (Fin n)`.

This splits `OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H2` cleanly into:
- `H1`: the dyadic case `p = 2` with a chart-contained free `ℤ_[2]`-orbit embedding into `ℝ^n`;
- `H2`: the odd-prime case `3 ≤ p` with a chart-contained free `ℤ_[p]`-orbit embedding into `ℝ^n`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1

/-- Dyadic (`p = 2`) higher-dimensional (`4 ≤ n`) free-orbit core with a chart-contained free
orbit embedding `ℤ_[2]` into `EuclideanSpace ℝ (Fin n)`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      [AddAction ℤ_[2] Y] [ContinuousVAdd ℤ_[2] Y],
      FaithfulVAdd ℤ_[2] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[2], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[2], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[2] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

/-- Odd-prime (`3 ≤ p`) higher-dimensional (`4 ≤ n`) free-orbit core with a chart-contained free
orbit embedding `ℤ_[p]` into `EuclideanSpace ℝ (Fin n)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ∀ [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ y : Y,
        (∀ g : ℤ_[p], g +ᵥ y = y → g = 0) ∧
        (∀ z : ℤ_[p], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) ∧
        Topology.IsEmbedding (fun z : ℤ_[p] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y))

lemma exists_pow_orbit_in_open {Y : Type*}
    [TopologicalSpace Y] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    {y : Y} {V : Set Y} (hV_open : IsOpen V) (hyV : y ∈ V) :
    ∃ k : ℕ, ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ k * z) +ᵥ y ∈ V := by
  have hcont : Continuous (fun z : ℤ_[p] => z +ᵥ y) := continuous_id.vadd continuous_const
  have h0 : (0 : ℤ_[p]) ∈ (fun z : ℤ_[p] => z +ᵥ y) ⁻¹' V := by
    simpa [zero_vadd] using hyV
  have hnhds : (fun z : ℤ_[p] => z +ᵥ y) ⁻¹' V ∈ nhds (0 : ℤ_[p]) :=
    (hV_open.preimage hcont).mem_nhds h0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
  refine ⟨k, fun z => ?_⟩
  apply hr_sub
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_le : ‖(p : ℤ_[p]) ^ k * z‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
    rw [norm_mul, PadicInt.norm_p_pow]
    have hz1 : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
    have hrew : ((p : ℝ) ^ (-(k : ℤ))) = ((p : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hrew]
    calc ((p : ℝ) ^ k)⁻¹ * ‖z‖ ≤ ((p : ℝ) ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = ((p : ℝ) ^ k)⁻¹ := mul_one _
  have h2k : (k : ℝ) ≤ (p : ℝ) ^ k := by
    have hnat : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2p : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le) k
    exact le_trans (by exact_mod_cast hnat) h2p
  have hlt_r : ((p : ℝ) ^ k)⁻¹ < r := by
    have h1r : 1 / r < (p : ℝ) ^ k := lt_of_lt_of_le hk h2k
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
    rw [inv_lt_comm₀ hpk_pos hr_pos, ← one_div]
    exact h1r
  exact lt_of_le_of_lt hnorm_le hlt_r

lemma free_chart_orbit_isEmbedding {n : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    {y : Y} (hfree : ∀ g : ℤ_[p], g +ᵥ y = y → g = 0)
    (hsrc : ∀ z : ℤ_[p], z +ᵥ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) :
    Topology.IsEmbedding (fun z : ℤ_[p] => (chartAt (EuclideanSpace ℝ (Fin n)) y) (z +ᵥ y)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) y
  have horb_cont : Continuous (fun z : ℤ_[p] => z +ᵥ y) := continuous_id.vadd continuous_const
  have hcomp_cont : Continuous (fun z : ℤ_[p] => e (z +ᵥ y)) :=
    e.continuousOn.comp_continuous horb_cont hsrc
  have hcomp_inj : Function.Injective (fun z : ℤ_[p] => e (z +ᵥ y)) := by
    intro z₁ z₂ heq
    dsimp only at heq
    have hv : z₁ +ᵥ y = z₂ +ᵥ y := e.injOn (hsrc z₁) (hsrc z₂) heq
    have hdiff : (z₁ - z₂) +ᵥ y = y := by
      calc (z₁ - z₂) +ᵥ y = (-z₂ + z₁) +ᵥ y := by rw [sub_eq_neg_add]
        _ = (-z₂) +ᵥ (z₁ +ᵥ y) := add_vadd (-z₂) z₁ y
        _ = (-z₂) +ᵥ (z₂ +ᵥ y) := by rw [hv]
        _ = (-z₂ + z₂) +ᵥ y := (add_vadd (-z₂) z₂ y).symm
        _ = y := by rw [neg_add_cancel, zero_vadd]
    exact sub_eq_zero.mp (hfree (z₁ - z₂) hdiff)
  exact (hcomp_cont.isClosedEmbedding hcomp_inj).isEmbedding

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H2 := by
  intro h1 h2 n hn Y _ _ _ _ _ p _ act hcont hfaith hfree_ex
  obtain ⟨y, hy_free⟩ := hfree_ex
  let e := chartAt (EuclideanSpace ℝ (Fin n)) y
  obtain ⟨k, hk⟩ := exists_pow_orbit_in_open p e.open_source (mem_chart_source _ y)
  let act' : AddAction ℤ_[p] Y :=
    { vadd := fun z x ↦ @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z) x
      zero_vadd := fun x ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * 0) x = x
        rw [mul_zero]
        exact act.zero_vadd x
      add_vadd := fun z₁ z₂ x ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * (z₁ + z₂)) x =
          @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₁)
            (@VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₂) x)
        rw [mul_add]
        exact act.add_vadd _ _ x }
  have hcont' : @ContinuousVAdd ℤ_[p] Y act'.toVAdd _ _ :=
    ⟨hcont.continuous_vadd.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)⟩
  have hp_ne : (p : ℤ_[p]) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hfaith' : @FaithfulVAdd ℤ_[p] Y act'.toVAdd := by
    refine ⟨fun {z₁ z₂} hz ↦ ?_⟩
    have hmul : (p : ℤ_[p]) ^ k * z₁ = (p : ℤ_[p]) ^ k * z₂ := hfaith.eq_of_vadd_eq_vadd hz
    exact mul_left_cancel₀ hp_ne hmul
  have hy_free' : ∀ g : ℤ_[p], @VAdd.vadd ℤ_[p] Y act'.toVAdd g y = y → g = 0 := by
    intro g hg
    have hmul : (p : ℤ_[p]) ^ k * g = 0 := hy_free ((p : ℤ_[p]) ^ k * g) hg
    exact (mul_eq_zero.mp hmul).resolve_left hp_ne
  have hemb : Topology.IsEmbedding
      (fun z : ℤ_[p] => (chartAt (EuclideanSpace ℝ (Fin n)) y)
        (@VAdd.vadd ℤ_[p] Y act'.toVAdd z y)) :=
    @free_chart_orbit_isEmbedding n Y _ _ _ p _ act' hcont' y hy_free' hk
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp2 : p = 2
  · subst hp2
    exact @h1 n hn Y _ _ _ _ _ act' hcont' hfaith' ⟨y, hy_free', hk, hemb⟩
  · exact @h2 n hn Y _ _ _ _ _ p _ (by omega) act' hcont' hfaith' ⟨y, hy_free', hk, hemb⟩

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R1
