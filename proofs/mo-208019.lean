import OMAStatements.S_mo_208019
import Mathlib

open OMA.S_mo_208019

theorem mw_le_edge {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : a i ≤ edge a :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))

theorem mw_edge_mem {n : ℕ} (a : Fin (n + 1) → ℝ) : ∃ i, a i = edge a := by
  have := Finset.max'_mem (Finset.univ.image a)
    ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

theorem mw_lower {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    1 / (z - edge a) ≤ cauchy a z := by
  obtain ⟨i0, hi0⟩ := mw_edge_mem a
  unfold cauchy
  rw [← hi0]
  apply Finset.single_le_sum (f := fun i => 1 / (z - a i)) (fun i _ => ?_) (Finset.mem_univ i0)
  have := mw_le_edge a i
  apply div_nonneg zero_le_one; linarith

theorem mw_upper {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    cauchy a z ≤ ((n : ℝ) + 1) / (z - edge a) := by
  unfold cauchy
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 1 / (z - a i) ≤ 1 / (z - edge a) := by
    intro i _
    have := mw_le_edge a i
    apply one_div_le_one_div_of_le (by linarith); linarith
  calc ∑ i, 1 / (z - a i) ≤ ∑ _i : Fin (n + 1), 1 / (z - edge a) := Finset.sum_le_sum h
    _ = ((n : ℝ) + 1) / (z - edge a) := by
      simp [Finset.card_univ, Fintype.card_fin]; ring

theorem mw_strict {n : ℕ} (a : Fin (n + 1) → ℝ) (x y : ℝ) (hx : edge a < x) (hxy : x < y) :
    cauchy a y < cauchy a x := by
  unfold cauchy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have := mw_le_edge a i
  apply one_div_lt_one_div_of_lt (by linarith); linarith

theorem mw_not_lt {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (h : ∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) : ¬ edge a < edge b := by
  intro hab
  set δ := (edge b - edge a) / ((n : ℝ) + 2) with hδ
  have hd : 0 < edge b - edge a := by linarith
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hδpos : 0 < δ := div_pos hd hn
  have hz : max (edge a) (edge b) < edge b + δ := by
    rw [max_eq_right hab.le]; linarith
  have h1 := mw_lower b (edge b + δ) (by linarith)
  have h2 := mw_upper a (edge b + δ) (by linarith)
  rw [h _ hz] at h2
  have e1 : 1 / (edge b + δ - edge b) = ((n : ℝ) + 2) / (edge b - edge a) := by
    rw [show edge b + δ - edge b = δ by ring, hδ]; field_simp
  have e2 : ((n : ℝ) + 1) / (edge b + δ - edge a) < ((n : ℝ) + 1) / (edge b - edge a) := by
    apply div_lt_div_of_pos_left (by positivity) hd; linarith
  have e3 : ((n : ℝ) + 1) / (edge b - edge a) < ((n : ℝ) + 2) / (edge b - edge a) := by
    apply div_lt_div_of_pos_right (by linarith) hd
  linarith

theorem mw_level_bounds {n : ℕ} (a : Fin (n + 1) → ℝ) (e x : ℝ) (he : 0 < e)
    (hx : IsLevel a e x) : 1 / e ≤ x - edge a ∧ x - edge a ≤ ((n : ℝ) + 1) / e := by
  obtain ⟨h1, h2⟩ := hx
  have hp : 0 < x - edge a := by linarith
  have l := mw_lower a x h1
  have u := mw_upper a x h1
  rw [h2] at l u
  constructor
  · rw [div_le_iff₀ he]; rw [div_le_iff₀ hp] at l; linarith
  · rw [le_div_iff₀ he]; rw [le_div_iff₀ hp] at u; linarith

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  refine ⟨fun h => ?_, fun e he => ⟨?_, ?_⟩⟩
  · have h1 := mw_not_lt a b h
    have h2 := mw_not_lt b a (fun z hz => (h z (by rwa [max_comm] at hz)).symm)
    linarith [not_lt.1 h1, not_lt.1 h2]
  · have hlo : edge a < edge a + 1 / e := by have := one_div_pos.2 he; linarith
    have hle : edge a + 1 / e ≤ edge a + ((n : ℝ) + 1) / e := by
      have : 1 / e ≤ ((n : ℝ) + 1) / e := by
        apply div_le_div_of_nonneg_right _ he.le; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
      linarith
    have hcont : ContinuousOn (cauchy a) (Set.Icc (edge a + 1 / e) (edge a + ((n : ℝ) + 1) / e)) := by
      unfold cauchy
      apply continuousOn_finsetSum
      intro i _
      apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      intro z hz
      have h1 := mw_le_edge a i
      have h2 := hz.1
      have h3 := one_div_pos.2 he
      show z - a i ≠ 0
      exact sub_ne_zero.2 (ne_of_gt (by linarith))
    have hfa : e ≤ cauchy a (edge a + 1 / e) := by
      have := mw_lower a _ hlo
      rwa [show edge a + 1 / e - edge a = 1 / e by ring, one_div_one_div] at this
    have hfb : cauchy a (edge a + ((n : ℝ) + 1) / e) ≤ e := by
      have := mw_upper a (edge a + ((n : ℝ) + 1) / e) (by linarith)
      rw [show edge a + ((n : ℝ) + 1) / e - edge a = ((n : ℝ) + 1) / e by ring] at this
      rwa [div_div_cancel₀ (by positivity)] at this
    obtain ⟨z, hz, hze⟩ := intermediate_value_Icc' hle hcont ⟨hfb, hfa⟩
    refine ⟨z, ⟨by linarith [hz.1], hze⟩, ?_⟩
    rintro w ⟨hw1, hw2⟩
    rcases lt_trichotomy w z with h | h | h
    · have := mw_strict a w z hw1 h; linarith
    · exact h
    · have := mw_strict a z w (by linarith [hz.1]) h; linarith
  · intro x y hx hy
    have bx := mw_level_bounds a e x he hx
    have hb := mw_level_bounds b e y he hy
    have hn : ((n : ℝ) + 1) / e - 1 / e = (n : ℝ) / e := by ring
    rw [abs_le]
    constructor <;> linarith
