import FormalConjectures.ErdosProblems.«1002»
import Mathlib

/-! # Erdős 1002: reduction to positive thresholds

Finite-sample reflection handles the zero and negative thresholds; the
positive thresholds and their upper tail are the remaining asymptotic input.
-/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos1002_erdos_1002_R2

open Real Set Filter Finset MeasureTheory Topology
open scoped ENNReal

/-- The finite-sample laws are atomless and have complementary reflected CDF values. -/
def H1 : Prop :=
  let f := fun (α : ℝ) (n : ℕ) ↦
    (1 / log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
  ∀ n : ℕ, 2 ≤ n → ∀ c : ℝ,
    volume {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n = c} = 0 ∧
    (volume {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n ≤ c}).toReal =
      1 - (volume {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n ≤ -c}).toReal

/-- The remaining asymptotic input: positive-threshold limits and their upper tail. -/
def H2 : Prop :=
  let f := fun (α : ℝ) (n : ℕ) ↦
    (1 / log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
  ∃ u : ℝ → ℝ, Tendsto u atTop (𝓝 1) ∧
    ∀ c : ℝ, 0 < c → Tendsto
      (fun n : ℕ ↦ (volume {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n ≤ c}).toReal)
      atTop (𝓝 (u c))

lemma volume_unit_interval : volume (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma countable_levels (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    {a : ℝ | (1 / log n) *
      (∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (a * k))) = c}.Countable := by
  let s := Finset.Icc (1 : ℕ) n
  let L : ℝ := 1 / log n
  let S : ℝ := ∑ k ∈ s, (k : ℝ)
  let A : ℝ := ∑ _k ∈ s, (1 / 2 : ℝ)
  let Z (a : ℝ) : ℤ := ∑ k ∈ s, ⌊a * (k : ℝ)⌋
  have hL : L ≠ 0 := by
    apply one_div_ne_zero
    exact (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hS : 0 < S := by
    have hmem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ))
      (fun k _ ↦ Nat.cast_nonneg k) hmem
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (↑(1 : ℕ) : ℝ)) h
  -- A level determines the point uniquely once the integer sum of floors is fixed.
  let r (z : ℤ) : ℝ := (A + (z : ℝ) - c / L) / S
  refine (Set.countable_range r).mono ?_
  intro a ha
  change L * (∑ k ∈ s, (1 / 2 - Int.fract (a * k))) = c at ha
  have hsum : (∑ k ∈ s, (1 / 2 - Int.fract (a * k))) = A - a * S + (Z a : ℝ) := by
    simp only [A, S, Z, Int.fract, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have ha' : A - a * S + (Z a : ℝ) = c / L := by
    apply (eq_div_iff hL).mpr
    rw [hsum] at ha
    simpa [mul_comm] using ha
  refine ⟨Z a, (div_eq_iff hS.ne').mpr ?_⟩
  linarith

private lemma reflection (n : ℕ) :
    ∀ᵐ a : ℝ ∂volume,
      (1 / log n) * (∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract ((1 - a) * k))) =
        -((1 / log n) * (∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (a * k)))) := by
  have h : ∀ᵐ a : ℝ ∂volume, a ∉ Set.range ((↑) : ℚ → ℝ) := by
    apply ae_iff.mpr
    simp only [not_not, Set.setOf_mem_eq]
    exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  filter_upwards [h] with a ha
  have ha' : Irrational a := ha
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkirr := ha'.mul_natCast hk0
  have hnz : Int.fract (a * (k : ℝ)) ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp he
    exact hkirr.ne_rational z 1 (by simpa using hz.symm)
  rw [show (1 - a) * (k : ℝ) = (k : ℝ) + -(a * k) by ring,
    Int.fract_natCast_add, Int.fract_neg hnz]
  ring

/-- Reflection preserves Lebesgue measure. The atomless assumption allows us to
replace the reflected closed superlevel set by a strict superlevel set. -/
private lemma symmetric_sublevel (F : ℝ → ℝ) (hm : Measurable F)
    (hr : ∀ᵐ a : ℝ ∂volume, F (1 - a) = -F a) (c : ℝ)
    (hnull : volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a = -c} = 0) :
    (volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a ≤ c}).toReal =
      1 - (volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a ≤ -c}).toReal := by
  let I := Set.Ioo (0 : ℝ) 1
  let B (t : ℝ) : Set ℝ := {a | a ∈ I ∧ F a ≤ t}
  let R (a : ℝ) : ℝ := 1 - a
  have hB (t : ℝ) : MeasurableSet (B t) :=
    measurableSet_Ioo.inter (measurableSet_le hm measurable_const)
  have havoid : ∀ᵐ a : ℝ ∂volume, ¬(a ∈ I ∧ F a = -c) :=
    ae_iff.mpr (by simpa only [not_not] using hnull)
  have heq : R ⁻¹' B c =ᵐ[(volume : Measure ℝ)] I \ B (-c) := by
    filter_upwards [hr, havoid] with a har han
    apply propext
    change ((1 - a ∈ I ∧ F (1 - a) ≤ c) ↔ (a ∈ I ∧ ¬(a ∈ I ∧ F a ≤ -c)))
    have hI : 1 - a ∈ I ↔ a ∈ I := by
      change (0 < 1 - a ∧ 1 - a < 1) ↔ (0 < a ∧ a < 1)
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [har, hI]
    constructor
    · rintro ⟨hai, hle⟩
      refine ⟨hai, ?_⟩
      rintro ⟨_, hle'⟩
      exact han ⟨hai, by linarith⟩
    · rintro ⟨hai, hnot⟩
      have hlt : -c < F a := lt_of_not_ge (fun hle ↦ hnot ⟨hai, hle⟩)
      exact ⟨hai, by linarith⟩
  have hpres : MeasurePreserving R volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left 1
  have hvol : volume (B c) = volume (I \ B (-c)) :=
    (hpres.measure_preimage (hB c).nullMeasurableSet).symm.trans (measure_congr heq)
  change volume.real (B c) = 1 - volume.real (B (-c))
  have hI : volume I = 1 := volume_unit_interval
  have hfin : volume I ≠ ∞ := by rw [hI]; exact ENNReal.one_ne_top
  have hsub : B (-c) ⊆ I := fun _ ha ↦ ha.1
  calc
    volume.real (B c) = volume.real (I \ B (-c)) := congrArg ENNReal.toReal hvol
    _ = volume.real I - volume.real (B (-c)) := measureReal_sdiff hsub (hB (-c)) hfin
    _ = 1 - volume.real (B (-c)) := by
      change (volume I).toReal - _ = _
      rw [hI, ENNReal.toReal_one]

lemma finite_sample_symmetry : H1 := by
  intro n hn c
  let F (a : ℝ) := (1 / log n) *
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (a * k))
  have hnull (t : ℝ) : volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a = t} = 0 :=
    ((countable_levels n hn t).mono (fun _ ha ↦ ha.2)).measure_zero volume
  have hm : Measurable F := by
    unfold F
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.sub (measurable_id.mul_const _).fract
  exact ⟨hnull c, symmetric_sublevel F hm (reflection n) c (hnull (-c))⟩

theorem main : H1 → H2 → type_of% @Erdos1002.erdos_1002 := by
  intro h1 h2
  obtain ⟨u, huTop, hu⟩ := h2
  let f := fun (α : ℝ) (n : ℕ) ↦
    (1 / log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
  let D (c : ℝ) (n : ℕ) := (volume {α | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n ≤ c}).toReal
  let g (c : ℝ) := if 0 < c then u c else if c < 0 then 1 - u (-c) else 1 / 2
  have hsym (c : ℝ) : D c =ᶠ[atTop] (fun n ↦ 1 - D (-c) n) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (h1 n hn c).2
  have hg (c : ℝ) : Tendsto (D c) atTop (𝓝 (g c)) := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hc' : 0 < -c := neg_pos.mpr hc
      have ht : Tendsto (fun n ↦ 1 - D (-c) n) atTop (𝓝 (1 - u (-c))) :=
        tendsto_const_nhds.sub (hu (-c) hc')
      simpa [g, not_lt.mpr hc.le, hc] using ht.congr' (hsym c).symm
    · have hz : D 0 =ᶠ[atTop] (fun _ ↦ (1 / 2 : ℝ)) := by
        filter_upwards [hsym 0] with n hn
        rw [neg_zero] at hn
        linarith
      simpa [g] using (tendsto_const_nhds.congr' hz.symm :
        Tendsto (D 0) atTop (𝓝 (1 / 2 : ℝ)))
    · simpa only [g, if_pos hc] using hu c hc
  refine ⟨g, ?_, ?_, ?_, hg⟩
  · intro a b hab
    apply le_of_tendsto_of_tendsto (hg a) (hg b)
    exact Eventually.of_forall (fun n ↦ by
      apply ENNReal.toReal_mono
      · apply ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
        rw [← volume_unit_interval]
        exact measure_mono (fun _ hx ↦ hx.1)
      · exact measure_mono (fun _ hx ↦ ⟨hx.1, hx.2.trans hab⟩))
  · have hneg : Tendsto (fun c : ℝ ↦ u (-c)) atBot (𝓝 1) :=
      huTop.comp tendsto_neg_atBot_atTop
    have ht : Tendsto (fun c : ℝ ↦ 1 - u (-c)) atBot (𝓝 0) := by
      simpa only [sub_self] using tendsto_const_nhds.sub hneg (f := fun _ : ℝ ↦ (1 : ℝ))
    apply ht.congr'
    filter_upwards [(eventually_gt_atTop (α := ℝᵒᵈ) 0)] with c hc
    change c < 0 at hc
    simp [g, not_lt.mpr hc.le, hc]
  · apply huTop.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    simp [g, hc]

end OMA.R_Erdos1002_erdos_1002_R2
