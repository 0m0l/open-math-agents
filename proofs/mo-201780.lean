import OMAStatements.S_mo_201780
import Mathlib

open OMA.S_mo_201780 in
theorem OMA.g_nonpos_iff (x : ℝ) : g x ≤ 0 ↔ x ≤ 0 := by
  unfold g
  constructor
  · intro h
    by_contra hx
    rw [not_le] at hx
    have : 0 < x * ((x - 4)^2 + 6) := mul_pos hx (by nlinarith [sq_nonneg (x-4)])
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h (by nlinarith [sq_nonneg (x-4)])

open OMA.S_mo_201780 in
theorem OMA.pen_pos (x : ℝ) (hx : 0 < x) : 0 < penalized x := by
  unfold penalized
  have hg : 0 < g x := by
    unfold g; exact mul_pos hx (by nlinarith [sq_nonneg (x-4)])
  rw [max_eq_right hg.le]
  unfold g
  nlinarith [sq_nonneg (x-4), mul_pos hx hx]

open OMA.S_mo_201780 in
theorem OMA.pen_of_nonpos (x : ℝ) (hx : x ≤ 0) : penalized x = -x := by
  unfold penalized
  rw [max_eq_left ((OMA.g_nonpos_iff x).mpr hx)]
  ring

open OMA.S_mo_201780 in
theorem OMA.pen_nonneg (x : ℝ) : 0 ≤ penalized x := by
  rcases le_or_gt x 0 with h | h
  · rw [OMA.pen_of_nonpos x h]; linarith
  · exact (OMA.pen_pos x h).le

open OMA.S_mo_201780 in
theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨hx1, hx2⟩, ε, hε, hloc⟩
    have hx0 : x ≤ 0 := (OMA.g_nonpos_iff x).mp hx2
    have hxe : x = 0 := by
      by_contra hne
      have hlt : x < 0 := lt_of_le_of_ne hx0 hne
      have hm : 0 < min (-x) (ε/2) := lt_min (by linarith) (by linarith)
      have hm1 : min (-x) (ε/2) ≤ -x := min_le_left _ _
      have hm2 : min (-x) (ε/2) ≤ ε/2 := min_le_right _ _
      have key := hloc (x + min (-x) (ε/2))
        ⟨by linarith, (OMA.g_nonpos_iff _).mpr (by linarith)⟩
        (by rw [show x + min (-x) (ε/2) - x = min (-x) (ε/2) by ring, abs_of_pos hm]; linarith)
      linarith
    subst hxe
    refine ⟨⟨hx1, hx2⟩, ?_⟩
    rintro y ⟨_, hy⟩
    have := (OMA.g_nonpos_iff y).mp hy
    simp only
    linarith
  · intro x
    have hf0 : feasible 0 := ⟨by norm_num, (OMA.g_nonpos_iff 0).mpr le_rfl⟩
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmin⟩
      have h1 := hmin 0 hf0
      have hx0 := (OMA.g_nonpos_iff x).mp hx2
      simp only at h1
      have hxe : x = 0 := by linarith
      subst hxe
      refine ⟨by norm_num, fun y _ => ?_⟩
      rw [OMA.pen_of_nonpos 0 le_rfl]
      have := OMA.pen_nonneg y
      linarith
    · rintro ⟨hx1, hmin⟩
      have h1 := hmin 0 (by norm_num)
      rw [OMA.pen_of_nonpos 0 le_rfl] at h1
      have hx0 : x ≤ 0 := by
        by_contra h
        rw [not_le] at h
        have := OMA.pen_pos x h
        linarith
      rw [OMA.pen_of_nonpos x hx0] at h1
      have hxe : x = 0 := by linarith
      subst hxe
      refine ⟨hf0, fun y hy => ?_⟩
      have := (OMA.g_nonpos_iff y).mp hy.2
      simp only
      linarith
  · refine ⟨3, by norm_num, ?_, 1, by norm_num, ?_⟩
    · rintro ⟨_, hmin⟩
      have h1 := hmin 0 (by norm_num)
      rw [OMA.pen_of_nonpos 0 le_rfl] at h1
      have h3 : penalized 3 = 18 := by
        unfold penalized g; norm_num
      linarith
    · intro y _ hne habs
      obtain ⟨ha, hb⟩ := abs_lt.mp habs
      have hy2 : 2 < y := by linarith
      have h3 : penalized 3 = 18 := by
        unfold penalized g; norm_num
      have hg : 0 < g y := by
        unfold g; exact mul_pos (by linarith) (by nlinarith [sq_nonneg (y-4)])
      have hpy : penalized y = -y + g y := by
        unfold penalized; rw [max_eq_right hg.le]
      rw [h3, hpy]
      unfold g
      have hsq : 0 < (y - 3)^2 := by
        have : y - 3 ≠ 0 := sub_ne_zero.mpr hne
        positivity
      nlinarith [mul_pos hsq (by linarith : (0:ℝ) < y - 2)]
