import OMAStatements.S_mo_130149
import Mathlib

/-!
Algebraic Hahn-Banach with a gauge. Fix y0 in Y and let C be the set of b - y + y0 with q b < r and
y in Y. C is convex, absorbent, contains 0 but not y0, so its gauge N is sublinear with N y0 at least 1.
Extend t * y0 to t into a linear g with g at most N. For y in Y, y0 - y lies in C, so
g y0 - g y is at most 1 = g y0, hence g y is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y hY hne q r hr0 hr
  obtain ⟨y0, hy0⟩ := hne
  have hy0ne : y0 ≠ 0 := by
    intro h
    have := hr y0 hy0
    rw [h, map_zero] at this
    linarith
  set C : Set X := {x | ∃ b y, q b < r ∧ y ∈ Y ∧ x = b - y + y0}
  have hC : Convex ℝ C := by
    intro x hx x' hx' a c ha hc hac
    obtain ⟨b1, y1, hb1, hy1, rfl⟩ := hx
    obtain ⟨b2, y2, hb2, hy2, rfl⟩ := hx'
    refine ⟨a • b1 + c • b2, a • y1 + c • y2, ?_, hY hy1 hy2 ha hc hac, ?_⟩
    · have hM := max_lt hb1 hb2
      have e1 := mul_le_mul_of_nonneg_left (le_max_left (q b1) (q b2)) ha
      have e2 := mul_le_mul_of_nonneg_left (le_max_right (q b1) (q b2)) hc
      calc q (a • b1 + c • b2) ≤ q (a • b1) + q (c • b2) := map_add_le_add q _ _
        _ = a * q b1 + c * q b2 := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
        _ < r := by nlinarith
    · obtain rfl : c = 1 - a := by linarith
      module
  have hball : q.ball 0 r ⊆ C := by
    intro b hb
    exact ⟨b, y0, (Seminorm.mem_ball_zero q).1 hb, hy0, by abel⟩
  have hAbs : Absorbent ℝ C := (q.absorbent_ball_zero hr0).mono hball
  have h0 : (0 : X) ∈ C := hball (by rw [Seminorm.mem_ball_zero, map_zero]; exact hr0)
  have hnot : y0 ∉ C := by
    rintro ⟨b, y, hb, hy, he⟩
    have hb' : b - y = 0 := by
      have h2 : b - y + y0 - y0 = y0 - y0 := by rw [← he]
      simpa using h2
    rw [sub_eq_zero.1 hb'] at hb
    linarith [hr y hy]
  have h1 : 1 ≤ gauge C y0 := one_le_gauge_of_notMem (hC.starConvex h0) hAbs.absorbs hnot
  have key : ∀ t : ℝ, t ≤ gauge C (t • y0) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · exact le_trans ht (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg ht.le, smul_eq_mul]
      exact le_mul_of_one_le_right ht.le h1
  let f0 : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton y0 (1 : ℝ) hy0ne
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear f0 (gauge C)
    (fun c hc x => by rw [gauge_smul_of_nonneg hc.le, smul_eq_mul])
    (fun x y => gauge_add_le hC hAbs x y)
    (by
      rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp only [f0, LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul, mul_one]
      exact key t)
  have hgy0 : g y0 = 1 :=
    (hg1 ⟨y0, Submodule.mem_span_singleton_self y0⟩).trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ hy0ne 1)
  refine ⟨g, ?_, ?_⟩
  · intro h
    rw [h, LinearMap.zero_apply] at hgy0
    exact zero_ne_one hgy0
  · intro y hy
    have hm : y0 - y ∈ C := ⟨0, y, by rw [map_zero]; exact hr0, hy, by abel⟩
    have := (hg2 (y0 - y)).trans (gauge_le_one_of_mem hm)
    rw [map_sub, hgy0] at this
    linarith
