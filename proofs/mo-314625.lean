import OMAStatements.S_mo_314625
import Mathlib

-- Problem: mo-314625
-- Upstream: https://mathoverflow.net/questions/314625
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H_mo_314625
open MeasureTheory Set OMA.S_mo_314625
open scoped ENNReal

def vv (x : Interval) : ℝ := Subtype.val (p := fun y => y ∈ Icc (0:ℝ) 1) x

theorem nrm (c : ℝ) : ‖onInterval c‖ = ‖c‖ := by
  simp [onInterval, Lp.norm_const]

theorem dimone (f : Lp ℝ ∞ mass) : f = (f PUnit.unit) • onSpectrum 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (f PUnit.unit) (onSpectrum 1), Lp.coeFn_const ∞ mass (1:ℝ)] with x h1 h2
  rw [h1, Pi.smul_apply]
  simp only [onSpectrum] at *
  rw [h2]
  simp

theorem hm : Measurable vv :=
  fun _ hs => (measurable_subtype_coe hs).nullMeasurableSet

theorem lebv (s : Set Interval) (_hs : MeasurableSet (α := BorelInterval) s) :
    leb s = volume (vv '' s) := by
  exact unitInterval.volume_apply

theorem posA (a b : ℝ) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1)
    (s : Set Interval) (hs : MeasurableSet (α := BorelInterval) s)
    (hsub : ∀ y : Interval, a < vv y → vv y < b → y ∈ s) : leb s ≠ 0 := by
  rw [lebv s hs]
  intro h
  have : volume (Set.Ioo a b) = 0 := by
    apply measure_mono_null _ h
    intro y hy
    exact ⟨(⟨y, by constructor <;> linarith [hy.1, hy.2]⟩ : BorelInterval), hsub _ hy.1 hy.2, rfl⟩
  rw [Real.volume_Ioo] at this
  simp at this
  linarith

theorem sepr :
    ∃ r : ℝ → Interval → ℝ,
      (∀ c, Measurable (r c) ∧ r c =ᵐ[leb] (onInterval c : Interval → ℝ)) ∧
      (∀ x y : Interval, x ≠ y → ∃ c, r c x ≠ r c y) ∧
      (∀ c, (∫ x, r c x ∂leb) = ∫ s, (onSpectrum c : PUnit.{1} → ℝ) s ∂mass) := by
  have key : ∀ c : ℝ, (fun x : Interval => if vv x = c then c + 1 else c)
      =ᵐ[leb] fun _ => c := by
    intro c
    have hs : MeasurableSet (α := BorelInterval) {x : Interval | vv x = c} :=
      measurableSet_eq_fun measurable_subtype_coe measurable_const
    have h0 : leb {x : Interval | vv x = c} = 0 := by
      refine (lebv _ hs).trans ?_
      apply measure_mono_null _ (Real.volume_singleton (a := c))
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null _ h0
    intro x hx
    by_contra h
    exact hx (if_neg h)
  refine ⟨fun c x => if vv x = c then c + 1 else c, ?_, ?_, ?_⟩
  · intro c
    refine ⟨Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const, ?_⟩
    exact (key c).trans (Lp.coeFn_const ∞ leb c).symm
  · intro x y hxy
    refine ⟨vv x, ?_⟩
    have : vv y ≠ vv x := by
      intro h
      exact hxy (Subtype.ext h).symm
    simp [this]
  · intro c
    rw [integral_congr_ae (key c), integral_congr_ae (show (onSpectrum c : PUnit.{1} → ℝ) =ᵐ[mass] fun _ => c from Lp.coeFn_const ∞ mass c)]
    simp

end OMA.H_mo_314625

open MeasureTheory Set OMA.S_mo_314625 OMA.H_mo_314625 in
theorem OMA.solution : type_of% @OMA.S_mo_314625.main := by
  refine ⟨?_, ?_, ?_, ?_, sepr, ?_⟩
  · exact (AddMonoidHomClass.isometry_iff_norm _).2 nrm
  · exact ((AddMonoidHomClass.isometry_iff_norm _).2 nrm).isClosedEmbedding.isClosed_range
  · intro c d
    simp [onInterval, Lp.const]
    rfl
  · intro χ
    exact Algebra.ext_id_iff.mpr trivial
  · rintro ⟨e, he⟩
    let B : Set Interval := {x | vv x ≤ 1/2}
    have hB : MeasurableSet (α := BorelInterval) B :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hBc : MeasurableSet (α := BorelInterval) Bᶜ := hB.compl
    have hA : MeasurableSet B := measurableSet_le hm measurable_const
    let f := indicatorConstLp ⊤ hA (measure_ne_top leb _) (1:ℝ)
    set a := (e f) PUnit.unit
    have hf : f = a • onInterval 1 := by
      apply e.injective
      rw [map_smul, he, ← dimone]
    have hae : ∀ᵐ x ∂leb, B.indicator (fun _ => (1:ℝ)) x = a := by
      have h1 := indicatorConstLp_coeFn (p := ⊤) (hs := hA) (hμs := measure_ne_top leb _) (c := (1:ℝ))
      have h2 := Lp.coeFn_smul a (onInterval 1)
      have h3 := Lp.coeFn_const ⊤ leb (1:ℝ)
      rw [← hf] at h2
      filter_upwards [h1, h2, h3] with x e1 e2 e3
      rw [← e1, e2, Pi.smul_apply]
      simp only [onInterval] at *
      rw [e3]
      simp
    rw [ae_iff] at hae
    by_cases ha : a = 1
    · apply posA (3/4) 1 (by norm_num) (by norm_num) le_rfl Bᶜ hBc _ (measure_mono_null _ hae)
      · intro y h1 _ h
        change vv y ≤ 1/2 at h
        linarith
      · intro x hx h
        simp [Set.indicator_of_notMem hx, ha] at h
    · apply posA 0 (1/2) le_rfl (by norm_num) (by norm_num) B hB _ (measure_mono_null _ hae)
      · intro y _ h2
        change vv y ≤ 1/2
        linarith
      · intro x hx h
        rw [Set.indicator_of_mem hx] at h
        exact ha (by simpa using h.symm)
