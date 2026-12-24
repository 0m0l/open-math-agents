import OMAStatements.S_mo_209918
import Mathlib

open scoped InnerProductSpace
open Topology Filter

noncomputable def gramDet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H) : ℂ :=
  Matrix.det (Matrix.of fun i j => ⟪y j, T (x i)⟫_ℂ)

lemma gramDet_analytic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (x y : Fin m → H) (U : Set ℂ) (W : ℂ → (H →L[ℂ] H))
    (hW : AnalyticOnNhd ℂ W U) :
    AnalyticOnNhd ℂ (fun z => gramDet x y (W z)) U := by
  have hent : ∀ i j, AnalyticOnNhd ℂ (fun z => ⟪y j, W z (x i)⟫_ℂ) U := by
    intro i j
    exact ((innerSL ℂ (y j)).comp (ContinuousLinearMap.apply ℂ H (x i))).comp_analyticOnNhd hW
  unfold gramDet
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply Finset.analyticOnNhd_fun_sum
  intro σ _
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ => hent _ _)

lemma gramDet_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (x y : Fin (n + 1) → H) (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (h : Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) ≤ n) : gramDet x y T = 0 := by
  by_contra hne
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hne
  let L : H →ₗ[ℂ] (Fin (n + 1) → ℂ) := LinearMap.pi fun j => (innerSL ℂ (y j)).toLinearMap
  let v : Fin (n + 1) → LinearMap.range (T : H →ₗ[ℂ] H) :=
    fun i => ⟨T (x i), LinearMap.mem_range_self _ _⟩
  have h1 : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (L.comp (LinearMap.range (T : H →ₗ[ℂ] H)).subtype)
    exact hrows
  have h2 := h1.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h2
  omega

lemma exists_gramDet_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (h : n < Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) :
    ∃ x y : Fin (n + 1) → H, gramDet x y T ≠ 0 := by
  classical
  let b := stdOrthonormalBasis ℂ (LinearMap.range (T : H →ₗ[ℂ] H))
  let e : Fin (n + 1) → Fin (Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) := Fin.castLE h
  have hx : ∀ i, ∃ xi, T xi = (b (e i) : H) := fun i => LinearMap.mem_range.mp (b (e i)).2
  choose x hx using hx
  refine ⟨x, fun j => (b (e j) : H), ?_⟩
  have hone : (Matrix.of fun i j => ⟪((b (e j) : LinearMap.range (T : H →ₗ[ℂ] H)) : H), T (x i)⟫_ℂ)
      = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    ext i j
    rw [Matrix.of_apply, hx i, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e j ≠ e i := fun hh => hij (Fin.castLE_injective h hh).symm
      simp [hij, hne]
  unfold gramDet
  rw [hone, Matrix.det_one]
  exact one_ne_zero

lemma zeros_countable {U : Set ℂ} (hU : IsPreconnected U) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) {z0 : ℂ} (hz0 : z0 ∈ U) (hne : g z0 ≠ 0) :
    {z ∈ U | g z = 0}.Countable := by
  have hd : DiscreteTopology ↥{z ∈ U | g z = 0} := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    have hev : ∀ᶠ z in 𝓝[≠] x, g z ≠ 0 := by
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      have hfr : ∃ᶠ z in 𝓝[≠] x, g z = 0 := hcon.mono fun z hz => not_not.mp hz
      exact hne (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hx.1 hfr hz0)
    refine disjoint_iff.mp (Filter.disjoint_principal_right.mpr ?_)
    filter_upwards [hev] with z hz hzZ using hz hzZ.2
  exact (HereditarilyLindelofSpace.isLindelof _).countable hd

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hUo hUc hW hfin
  by_contra hcon
  push Not at hcon
  choose zN hzU hzr using hcon
  have hex : ∀ n, ∃ x y : Fin (n + 1) → H, gramDet x y (W (zN n)) ≠ 0 := fun n => by
    have := hfin (zN n) (hzU n)
    exact exists_gramDet_ne_zero (W (zN n)) (hzr n)
  choose x y hxy using hex
  have hcount : ∀ n, {z ∈ U | gramDet (x n) (y n) (W z) = 0}.Countable := fun n =>
    zeros_countable hUc (gramDet_analytic (x n) (y n) U W hW) (hzU n) (hxy n)
  have hsub : U ⊆ ⋃ n, {z ∈ U | gramDet (x n) (y n) (W z) = 0} := by
    intro z hz
    have := hfin z hz
    exact Set.mem_iUnion.mpr ⟨_, hz, gramDet_eq_zero (x _) (y _) (W z) le_rfl⟩
  have hUcount : U.Countable := (Set.countable_iUnion hcount).mono hsub
  have h0 : MeasureTheory.volume U = 0 := hUcount.measure_zero _
  have hpos := hUo.measure_pos MeasureTheory.volume ⟨zN 0, hzU 0⟩
  rw [h0] at hpos
  exact lt_irrefl _ hpos
