import OMAStatements.S_mo_255404
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open OMA.S_mo_255404
open MeasureTheory Set Filter Topology

namespace OMA.P_mo_255404

lemma transferLim (t : ℝ) (ht : |t| < 1) (f : ℕ → ℕ)
    (hf : ∀ r, r ≤ f r) (u v : Bool) :
    Tendsto (fun r => transfer t (f r) u v) atTop (𝓝 (1 / 2)) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht).comp
    (tendsto_atTop_mono hf tendsto_id)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := sign u * sign v)).mul hp)).div_const 2
  simpa [transfer, Function.comp_def] using h

lemma weightLim (t : ℝ) (ht : |t| < 1) (a : ℤ) (n : ℕ)
    (s : Configuration) (u v : Bool) :
    Tendsto (fun r => blockWeight t a n s r u v) atTop
      (𝓝 (blockProduct t a n s / 2)) := by
  have h₁ := transferLim t ht (fun r => r + 1) (by omega) u (s a)
  have h₂ := transferLim t ht (fun r => r + 1) (by omega) (s (a + n)) v
  have h₃ := transferLim t ht (fun r => 2 * r + n + 2) (by omega) u v
  have h := ((h₁.mul (tendsto_const_nhds (x := blockProduct t a n s))).mul h₂).div h₃
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  change Tendsto (fun r => blockWeight t a n s r u v) atTop
    (𝓝 ((1 / 2 * blockProduct t a n s * (1 / 2)) / (1 / 2))) at h
  convert h using 1 <;> ring

lemma exactBlock (t : ℝ) (ht : |t| < 1) (μ : Measure Configuration)
    (hm : BoundaryBounds t μ) (a : ℤ) (n : ℕ) (s : Configuration) :
    μ.real (block a n s) = blockProduct t a n s / 2 := by
  let c := blockProduct t a n s / 2
  have hb (e : ℝ) (he : 0 < e) :
      c - e ≤ μ.real (block a n s) ∧ μ.real (block a n s) ≤ c + e := by
    have hl : ∀ᶠ r in atTop, ∀ u v, c - e < blockWeight t a n s r u v := by
      apply eventually_all.mpr
      intro u
      apply eventually_all.mpr
      intro v
      exact (weightLim t ht a n s u v).eventually_const_lt (by change c - e < c; linarith)
    have hu : ∀ᶠ r in atTop, ∀ u v, blockWeight t a n s r u v < c + e := by
      apply eventually_all.mpr
      intro u
      apply eventually_all.mpr
      intro v
      exact (weightLim t ht a n s u v).eventually_lt_const (by change c < c + e; linarith)
    obtain ⟨r, hr, hr'⟩ := (hl.and hu).exists
    exact hm a n s r (c - e) (c + e) (fun u v => (hr u v).le)
      (fun u v => (hr' u v).le)
  change μ.real (block a n s) = c
  rcases lt_trichotomy (μ.real (block a n s)) c with h | h | h
  · have h' := hb ((c - μ.real (block a n s)) / 2) (by linarith)
    linarith [h'.1]
  · exact h
  · have h' := hb ((μ.real (block a n s) - c) / 2) (by linarith)
    linarith [h'.2]

lemma covered (I : Finset ℤ) : ∃ a n, I ⊆ sites a n := by
  let J := insert 0 I
  have hJ : J.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let a := J.min' hJ
  let b := J.max' hJ
  have hab : a ≤ b := Finset.min'_le_max' J hJ
  refine ⟨a, (b-a).toNat, ?_⟩
  intro i hi
  have hiJ : i ∈ J := Finset.mem_insert_of_mem hi
  have h₁ : a ≤ i := Finset.min'_le J i hiJ
  have h₂ : i ≤ b := Finset.le_max' J i hiJ
  rw [sites, Finset.mem_Icc]
  exact ⟨h₁, by omega⟩

lemma equalMeasures (μ ν : Measure Configuration) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ a n s, μ (block a n s) = ν (block a n s)) :
    μ = ν := by
  classical
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℤ => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders C).mp hC
    obtain ⟨a, n, hI⟩ := covered I
    let J := sites a n
    let T := {f : (J → Bool) // Finset.restrict₂ (π := fun _ : ℤ => Bool) hI f ∈ S}
    let D (f : T) : Set Configuration := cylinder J {f.val}
    have hD : cylinder I S = ⋃ f : T, D f := by
      ext x
      simp only [mem_cylinder, mem_iUnion, D, mem_singleton_iff]
      constructor
      · intro hx
        exact ⟨⟨J.restrict x, hx⟩, rfl⟩
      · rintro ⟨f, hf⟩
        have hh := f.property
        rw [← hf] at hh
        exact hh
    have hpair : Pairwise (fun f g => Disjoint (D f) (D g)) := by
      intro f g hfg
      rw [Set.disjoint_left]
      intro x hx hy
      apply hfg
      apply Subtype.ext
      exact ((mem_cylinder J _ x).mp hx).symm.trans ((mem_cylinder J _ x).mp hy)
    have hmD (f : T) : MeasurableSet (D f) := MeasurableSet.cylinder _ (measurableSet_singleton _)
    rw [hD, measure_iUnion hpair hmD, measure_iUnion hpair hmD]
    apply tsum_congr
    intro f
    let s : Configuration := fun i => if hi : i ∈ J then f.val ⟨i, hi⟩ else false
    have hs : J.restrict s = f.val := by
      funext i
      simp [s, Finset.restrict_def, i.property]
    have he : D f = block a n s := by
      change cylinder (α := fun _ : ℤ => Bool) J {f.val} = cylinder (α := fun _ : ℤ => Bool) J {J.restrict s}
      rw [hs]
    rw [he, h]
  · simp

end OMA.P_mo_255404

open OMA.P_mo_255404

theorem OMA.solution : type_of% @OMA.S_mo_255404.main := by
  constructor
  · intro t m n u v
    cases u <;> cases v <;>
      simp [Fintype.sum_bool, transfer, sign, pow_add] <;> ring
  · intro t ht
    refine ⟨exactBlock t ht, ?_⟩
    intro μ ν _ _ hμ hν
    apply equalMeasures μ ν
    intro a n s
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    exact (exactBlock t ht μ hμ a n s).trans (exactBlock t ht ν hν a n s).symm
