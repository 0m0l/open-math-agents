import OMAStatements.S_mo_201780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  have hg : ∀ x : ℝ, OMA.S_mo_201780.g x ≤ 0 ↔ x ≤ 0 := by
    intro x; unfold OMA.S_mo_201780.g
    constructor
    · intro h; by_contra hx; push Not at hx
      have : 0 < x * ((x - 4) ^ 2 + 6) := mul_pos hx (by positivity)
      linarith
    · intro hx; nlinarith [sq_nonneg (x - 4)]
  have hgpos : ∀ x : ℝ, 0 < x → OMA.S_mo_201780.g x = x * ((x - 4) ^ 2 + 6) := fun x _ => rfl
  have hpen : ∀ t : ℝ, OMA.S_mo_201780.penalized t = -t + max 0 (OMA.S_mo_201780.g t) := fun t => rfl
  have hpneg : ∀ t : ℝ, t ≤ 0 → OMA.S_mo_201780.penalized t = -t := by
    intro t ht; rw [hpen, max_eq_left ((hg t).2 ht)]; ring
  have hppos : ∀ t : ℝ, 0 < t → OMA.S_mo_201780.penalized t = t * ((t - 4) ^ 2 + 5) := by
    intro t ht
    have : 0 < OMA.S_mo_201780.g t := by rw [hgpos t ht]; exact mul_pos ht (by positivity)
    rw [hpen, max_eq_right this.le, hgpos t ht]; ring
  have hGlob : ∀ x, OMA.S_mo_201780.GlobalMin (fun t => -t) OMA.S_mo_201780.feasible x ↔ x = 0 := by
    intro x
    constructor
    · rintro ⟨⟨_, hx⟩, h⟩
      have h0 := h 0 ⟨by norm_num, by rw [hg]⟩
      have := (hg x).1 hx
      simp only at h0
      linarith
    · rintro rfl
      refine ⟨⟨by norm_num, by rw [hg]⟩, fun y ⟨_, hy⟩ => ?_⟩
      have := (hg y).1 hy
      simp only; linarith
  have hGlobP : ∀ x, OMA.S_mo_201780.GlobalMin OMA.S_mo_201780.penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
    intro x
    constructor
    · rintro ⟨hx, h⟩
      have h0 := h 0 (by norm_num)
      rw [hpneg 0 le_rfl] at h0
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [hpneg x hx0] at h0; linarith
      · rw [hppos x hx0] at h0
        have : 0 < x * ((x - 4) ^ 2 + 5) := mul_pos hx0 (by positivity)
        linarith
    · rintro rfl
      refine ⟨by norm_num, fun y hy => ?_⟩
      rw [hpneg 0 le_rfl]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [hpneg y hy0]; linarith
      · rw [hppos y hy0]
        have : 0 < y * ((y - 4) ^ 2 + 5) := mul_pos hy0 (by positivity)
        linarith
  refine ⟨?_, fun x => by rw [hGlob, hGlobP], ?_⟩
  · rintro x ⟨⟨hx1, hx2⟩, ε, hε, hloc⟩
    rw [hGlob]
    have hx0 := (hg x).1 hx2
    by_contra hne
    have hxl : x < 0 := lt_of_le_of_ne hx0 hne
    have hy1 : x < min 0 (x + ε / 2) := lt_min hxl (by linarith)
    have hy2 : min 0 (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
    have hy3 : min 0 (x + ε / 2) ≤ 0 := min_le_left _ _
    have := hloc (min 0 (x + ε / 2)) ⟨by linarith, (hg _).2 hy3⟩
      (by rw [abs_lt]; constructor <;> linarith)
    simp only at this
    linarith
  · refine ⟨3, by norm_num, fun h => by rw [hGlobP] at h; norm_num at h, 1, one_pos, ?_⟩
    intro y _ hne hyd
    rw [abs_lt] at hyd
    have hy0 : 0 < y := by linarith [hyd.1]
    rw [hppos 3 (by norm_num), hppos y hy0]
    have h1 : 0 < (y - 3) ^ 2 := by
      have : y - 3 ≠ 0 := sub_ne_zero.2 hne
      positivity
    have h2 : 0 < y - 2 := by linarith [hyd.1]
    nlinarith [mul_pos h1 h2]
