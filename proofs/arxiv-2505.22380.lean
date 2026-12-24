import OMAStatements.S_arxiv_2505_22380
import Mathlib

lemma OMA.P2505.key (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x + y + 1 / (x * y) - 3 =
      ((Real.sqrt x * Real.sqrt y) ^ 2 * (Real.sqrt x - Real.sqrt y) ^ 2 +
        (Real.sqrt x * Real.sqrt y - 1) ^ 2 * (2 * (Real.sqrt x * Real.sqrt y) + 1)) / (x * y) := by
  have ha := Real.sq_sqrt hx.le
  have hb := Real.sq_sqrt hy.le
  have hxy : x * y ≠ 0 := (mul_pos hx hy).ne'
  rw [eq_div_iff hxy]
  field_simp
  have e1 : (Real.sqrt x * Real.sqrt y) ^ 2 = x * y := by rw [mul_pow, ha, hb]
  set a := Real.sqrt x
  set b := Real.sqrt y
  rw [← ha, ← hb]
  ring

lemma OMA.P2505.ge (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 3 ≤ x + y + 1 / (x * y) := by
  have := OMA.P2505.key x y hx hy
  have hnum : 0 ≤ (Real.sqrt x * Real.sqrt y) ^ 2 * (Real.sqrt x - Real.sqrt y) ^ 2 +
        (Real.sqrt x * Real.sqrt y - 1) ^ 2 * (2 * (Real.sqrt x * Real.sqrt y) + 1) := by
    have : 0 ≤ Real.sqrt x * Real.sqrt y := by positivity
    positivity
  have : 0 ≤ x + y + 1 / (x * y) - 3 := by
    rw [this]; exact div_nonneg hnum (mul_pos hx hy).le
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22380.main := by
  intro t ht
  refine ⟨?_, ?_⟩
  · ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ici, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      have := OMA.P2505.ge x y hx hy
      nlinarith
    · intro hs
      set c := s / t with hc
      have hc3 : 3 ≤ c := by rw [hc, le_div_iff₀ ht]; linarith
      have hcont : ContinuousOn (fun x : ℝ => x + x + 1 / (x * x)) (Set.Icc 1 c) := by
        apply ContinuousOn.add (by fun_prop)
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        have : (1 : ℝ) ≤ x := hx.1
        positivity
      have h1c : (1 : ℝ) ≤ c := by linarith
      have hmem : c ∈ Set.Icc ((fun x : ℝ => x + x + 1 / (x * x)) 1)
          ((fun x : ℝ => x + x + 1 / (x * x)) c) := by
        refine ⟨by norm_num; linarith, ?_⟩
        have : 0 ≤ 1 / (c * c) := by positivity
        simp only
        linarith
      obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc h1c hcont hmem
      have hx0 : 0 < x := by linarith [hx.1]
      refine ⟨x, x, ⟨hx0, hx0⟩, ?_⟩
      simp only at hxc
      rw [hxc, hc]
      field_simp
  · intro x y hx hy h
    have h3 : x + y + 1 / (x * y) - 3 = 0 := by
      have : t * (x + y + 1 / (x * y) - 3) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 ht.ne'
      · exact h0
    rw [OMA.P2505.key x y hx hy, div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · have hp : 0 < Real.sqrt x * Real.sqrt y := by positivity
      have hA : 0 ≤ (Real.sqrt x * Real.sqrt y) ^ 2 * (Real.sqrt x - Real.sqrt y) ^ 2 := by
        positivity
      have hB : 0 ≤ (Real.sqrt x * Real.sqrt y - 1) ^ 2 * (2 * (Real.sqrt x * Real.sqrt y) + 1) := by
        positivity
      have hA0 : (Real.sqrt x * Real.sqrt y) ^ 2 * (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by
        linarith
      have hB0 : (Real.sqrt x * Real.sqrt y - 1) ^ 2 * (2 * (Real.sqrt x * Real.sqrt y) + 1) = 0 := by
        linarith
      have hab : Real.sqrt x = Real.sqrt y := by
        rcases mul_eq_zero.mp hA0 with h | h
        · exact absurd h (by positivity)
        · exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
      have hg : Real.sqrt x * Real.sqrt y = 1 := by
        rcases mul_eq_zero.mp hB0 with h | h
        · exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
        · nlinarith
      have hxy : x = y := by
        rw [← Real.sq_sqrt hx.le, ← Real.sq_sqrt hy.le, hab]
      subst hxy
      have hx1 : x = 1 := by
        have := Real.mul_self_sqrt hx.le
        linarith
      exact ⟨hx1, hx1⟩
    · exact absurd h3 (mul_pos hx hy).ne'
