import OMAStatements.S_mo_338328
import Mathlib

namespace OMA.Aux338328

open Filter Set
open scoped Topology

def IsQ (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

noncomputable def f (x : ℝ) : ℝ := by
  classical
  exact if IsQ x then 1 else 0

lemma f_pos {x : ℝ} (h : IsQ x) : f x = 1 := by
  unfold f
  rw [if_pos h]

lemma f_neg {x : ℝ} (h : ¬ IsQ x) : f x = 0 := by
  unfold f
  rw [if_neg h]

lemma r1 {x : ℝ} (h : IsQ x) : IsQ (5 / 4 * x) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨5 / 4 * q, by push_cast; ring⟩

lemma r2 {x : ℝ} (h : IsQ x) : IsQ (5 / 4 * x / (1 - x)) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨5 / 4 * q / (1 - q), by push_cast; ring⟩

lemma r3 {x : ℝ} (h : IsQ x) : IsQ (5 / 4 * x / (1 + x)) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨5 / 4 * q / (1 + q), by push_cast; ring⟩

lemma i1 {x : ℝ} (h : IsQ (5 / 4 * x)) : IsQ x := by
  obtain ⟨q, hq⟩ := h
  exact ⟨4 / 5 * q, by push_cast; rw [hq]; ring⟩

lemma i2 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) (h : IsQ (5 / 4 * x / (1 - x))) : IsQ x := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q / (5 / 4 + q), ?_⟩
  push_cast
  rw [hq]
  have h1 : (0 : ℝ) < 1 - x := by linarith
  have h2 : (0 : ℝ) < 5 / 4 * x / (1 - x) := div_pos (by linarith) h1
  have h3 : (5 : ℝ) / 4 + 5 / 4 * x / (1 - x) ≠ 0 := by linarith
  rw [div_eq_iff h3]
  field_simp
  ring

lemma i3 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) (h : IsQ (5 / 4 * x / (1 + x))) : IsQ x := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q / (5 / 4 - q), ?_⟩
  push_cast
  rw [hq]
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h4 : (5 : ℝ) / 4 - 5 / 4 * x / (1 + x) = 5 / 4 / (1 + x) := by
    field_simp
    ring
  have h3 : (5 : ℝ) / 4 - 5 / 4 * x / (1 + x) ≠ 0 := by
    rw [h4]
    positivity
  rw [div_eq_iff h3]
  field_simp
  ring

lemma rec_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    f x = (1 / 2) * f (5 / 4 * x) + (1 / 4) * (1 - x) * f (5 / 4 * x / (1 - x))
      + (1 / 4) * (1 + x) * f (5 / 4 * x / (1 + x)) := by
  by_cases h : IsQ x
  · rw [f_pos h, f_pos (r1 h), f_pos (r2 h), f_pos (r3 h)]
    ring
  · rw [f_neg h, f_neg (fun h' => h (i1 h')), f_neg (fun h' => h (i2 hx0 hx1 h')),
      f_neg (fun h' => h (i3 hx0 hx1 h'))]
    ring

lemma nolim : ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hbase : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hbase, Eventually.of_forall (fun n => ?_)⟩
    show (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have hbase2 : Tendsto (fun n : ℕ => Real.sqrt 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := hbase.const_mul (Real.sqrt 2)
    simpa using this
  have hs2 : Tendsto (fun n : ℕ => Real.sqrt 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hbase2, Eventually.of_forall (fun n => ?_)⟩
    show (0 : ℝ) < Real.sqrt 2 * (1 / ((n : ℝ) + 1))
    positivity
  have e1 : ∀ n : ℕ, f (1 / ((n : ℝ) + 1)) = 1 := by
    intro n
    exact f_pos ⟨1 / ((n : ℚ) + 1), by push_cast; ring⟩
  have e2 : ∀ n : ℕ, f (Real.sqrt 2 * (1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    apply f_neg
    rintro ⟨q, hq⟩
    apply irrational_sqrt_two
    refine ⟨q * ((n : ℚ) + 1), ?_⟩
    push_cast
    rw [hq]
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
  have t1 : Tendsto (fun n : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    have := hL.comp hs1
    refine this.congr (fun n => ?_)
    exact e1 n
  have t2 : Tendsto (fun n : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    have := hL.comp hs2
    refine this.congr (fun n => ?_)
    exact e2 n
  have l1 : L = 1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have l2 : L = 0 := tendsto_nhds_unique t2 tendsto_const_nhds
  rw [l1] at l2
  exact one_ne_zero l2

end OMA.Aux338328

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  refine ⟨5 / 4, OMA.Aux338328.f, OMA.Aux338328.f, by norm_num, by norm_num, ⟨?_, ?_⟩,
    OMA.Aux338328.nolim⟩
  · intro x _
    rfl
  · intro x hx
    exact OMA.Aux338328.rec_eq hx.1 hx.2
