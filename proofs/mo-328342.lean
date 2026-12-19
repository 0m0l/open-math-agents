import OMAStatements.S_mo_328342
import Mathlib

namespace OMA.S_mo_328342

theorem bounds_iff (cs : List (ℚ × ℚ)) (t : ℝ) :
    (∀ c ∈ cs, (c.1 : ℝ) * t ≤ c.2) ↔
      feasible cs = true ∧ (∀ l ∈ lower cs, (l : ℝ) ≤ t) ∧ (∀ h ∈ upper cs, t ≤ (h : ℝ)) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · unfold feasible
      rw [List.all_eq_true]
      intro c hc
      simp only [decide_eq_true_eq]
      by_cases h0 : c.1 = 0
      · right
        have := H c hc
        rw [h0, Rat.cast_zero, zero_mul] at this
        exact_mod_cast this
      · exact Or.inl h0
    · intro l hl
      unfold lower at hl
      rw [List.mem_filterMap] at hl
      obtain ⟨⟨s, r⟩, hc, hcl⟩ := hl
      simp only at hcl
      split_ifs at hcl with hs
      cases hcl
      have h1 := H (s, r) hc
      simp only at h1
      have hs' : (s : ℝ) < 0 := by exact_mod_cast hs
      push_cast
      rw [div_le_iff_of_neg hs']
      linarith
    · intro h hh
      unfold upper at hh
      rw [List.mem_filterMap] at hh
      obtain ⟨⟨s, r⟩, hc, hch⟩ := hh
      simp only at hch
      split_ifs at hch with hs
      cases hch
      have h1 := H (s, r) hc
      simp only at h1
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      push_cast
      rw [le_div_iff₀ hs']
      linarith
  · rintro ⟨hf, hl, hu⟩ ⟨s, r⟩ hc
    simp only
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have := hl (r / s) (by
        unfold lower
        rw [List.mem_filterMap]
        exact ⟨(s, r), hc, by simp [hs]⟩)
      have hs' : (s : ℝ) < 0 := by exact_mod_cast hs
      push_cast at this
      rw [div_le_iff_of_neg hs'] at this
      linarith
    · unfold feasible at hf
      rw [List.all_eq_true] at hf
      have := hf (s, r) hc
      simp only [decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd hs h
      · rw [hs, Rat.cast_zero, zero_mul]
        exact_mod_cast h
    · have := hu (r / s) (by
        unfold upper
        rw [List.mem_filterMap]
        exact ⟨(s, r), hc, by simp [hs]⟩)
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      push_cast at this
      rw [le_div_iff₀ hs'] at this
      linarith

theorem key {n : ℕ} (m : Fin n → Term) (i j : Fin n)
    (hb : ((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) (t : ℝ) (k : Fin n) :
    ∃ c ∈ constraints m i j,
      value (m k) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) -
        value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) =
        (c.1 : ℝ) * t - c.2 := by
  refine ⟨_, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
  simp only [value, chart]
  split_ifs with ha
  · have hb' := hb ha
    have hb'' : ((m i).v : ℝ) - (m j).v ≠ 0 := by exact_mod_cast hb'
    push_cast
    field_simp
    ring
  · have ha' : ((m i).u : ℝ) - (m j).u ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

theorem key' {n : ℕ} (m : Fin n → Term) (i j : Fin n)
    (hb : ((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) (t : ℝ) :
    ∀ c ∈ constraints m i j, ∃ k : Fin n,
      value (m k) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) -
        value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) =
        (c.1 : ℝ) * t - c.2 := by
  intro c hc
  unfold constraints at hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨k, ?_⟩
  simp only [value, chart]
  split_ifs with ha
  · have hb' := hb ha
    have hb'' : ((m i).v : ℝ) - (m j).v ≠ 0 := by exact_mod_cast hb'
    push_cast
    field_simp
    ring
  · have ha' : ((m i).u : ℝ) - (m j).u ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

theorem on_line {n : ℕ} (m : Fin n → Term) (i j : Fin n)
    (hb : ((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) (t : ℝ) :
    value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) =
      value (m j) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) := by
  simp only [value, chart]
  split_ifs with ha
  · have hb' := hb ha
    have hb'' : ((m i).v : ℝ) - (m j).v ≠ 0 := by exact_mod_cast hb'
    have ha' : ((m i).u : ℝ) - (m j).u = 0 := by exact_mod_cast ha
    push_cast
    field_simp
    linear_combination (t * (((m i).v : ℝ) - (m j).v)) * ha'
  · have ha' : ((m i).u : ℝ) - (m j).u ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

end OMA.S_mo_328342

open OMA.S_mo_328342 in
theorem OMA.solution : type_of% @OMA.S_mo_328342.main := by
  intro n m hinj p
  have hb : ∀ i j : Fin n, i ≠ j →
      (((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) := by
    intro i j hij hu hv
    apply hij
    apply hinj
    have h1 : (m i).u = (m j).u := by exact_mod_cast sub_eq_zero.mp hu
    have h2 : (m i).v = (m j).v := by exact_mod_cast sub_eq_zero.mp hv
    simp [h1, h2]
  constructor
  · rintro ⟨i, j, hij, heq, hmax⟩
    refine ⟨i, j, hij, ?_⟩
    simp only
    have hbij := hb i j hij
    -- the parameter
    set A : ℚ := (m i).u - (m j).u with hA
    set Bq : ℚ := (m i).v - (m j).v with hB
    set D : ℚ := (m j).c - (m i).c with hD
    have hline : (A : ℝ) * p.1 + (Bq : ℝ) * p.2 = D := by
      simp only [value] at heq
      rw [hA, hB, hD]
      push_cast
      linarith
    have hp : ∃ t : ℝ, p = chart A Bq D t := by
      by_cases ha : A = 0
      · refine ⟨p.1, ?_⟩
        have hb' : (Bq : ℝ) ≠ 0 := by exact_mod_cast hbij ha
        have ha' : (A : ℝ) = 0 := by exact_mod_cast ha
        simp only [chart, if_pos ha]
        ext
        · rfl
        · push_cast
          field_simp
          rw [ha', zero_mul, zero_add] at hline
          linarith
      · refine ⟨p.2, ?_⟩
        have ha' : (A : ℝ) ≠ 0 := by exact_mod_cast ha
        simp only [chart, if_neg ha]
        ext
        · push_cast
          field_simp
          linarith
        · rfl
    obtain ⟨t, rfl⟩ := hp
    refine (bounds_iff _ t).mp ?_ |>.elim (fun hf hr => ⟨hf, t, hr.1, hr.2, rfl⟩)
    intro c hc
    obtain ⟨k, hk⟩ := key' m i j hbij t c hc
    have := hmax k
    linarith
  · rintro ⟨i, j, hij, hcs⟩
    simp only at hcs
    obtain ⟨hf, t, hl, hu, rfl⟩ := hcs
    have hbij := hb i j hij
    have hall := (bounds_iff (constraints m i j) t).mpr ⟨hf, hl, hu⟩
    refine ⟨i, j, hij, on_line m i j hbij t, fun k => ?_⟩
    obtain ⟨c, hc, hk⟩ := key m i j hbij t k
    have := hall c hc
    linarith
