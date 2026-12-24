import OMAStatements.S_arxiv_2403_01531
/- References:
Jiming Ma, Baohua Xie, Mengmeng Xu, Complex Hyperbolic Geometry of Chain Links, Proposition 3.4, 2024, https://arxiv.org/abs/2403.01531
-/

open OMA.S_arxiv_2403_01531

private theorem inner_bound {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : a ≤ 1 := by
  nlinarith [sq_nonneg (a - 1), sq_nonneg b]

private theorem horizontal_bounds {x y t u : ℝ} {k : ℤ}
    (h : (x, y, t, u) ∈ starSphere k) :
    -1 ≤ x + 2 * (k : ℝ) ∧ x + 2 * (k : ℝ) ≤ 1 := by
  obtain ⟨hu, he⟩ := h
  have hb := inner_bound he
  change (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u ≤ 1 at hb
  change 0 ≤ u at hu
  constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x + 2 * (k : ℝ) + 1),
    sq_nonneg (x + 2 * (k : ℝ) - 1)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · intro k hk
    apply Set.disjoint_left.mpr
    rintro ⟨x, y, t, u⟩ h₀ hk'
    obtain ⟨hl, hr⟩ := horizontal_bounds h₀
    obtain ⟨hl', hr'⟩ := horizontal_bounds hk'
    norm_num at hl hr
    rcases le_abs.mp hk with h | h
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
      linarith
    · have : (2 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast h
      linarith
  · ext ⟨x, y, t, u⟩
    constructor
    · rintro ⟨h₀, h₁⟩
      obtain ⟨hl, hr⟩ := horizontal_bounds h₀
      obtain ⟨hl', hr'⟩ := horizontal_bounds h₁
      norm_num at hl hr'
      have hx : x = -1 := by linarith
      subst x
      change 0 ≤ u ∧ _ at h₀
      obtain ⟨hu, he⟩ := h₀
      norm_num at he
      have hb := inner_bound he
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      subst y
      have hu' : u = 0 := by nlinarith
      subst u
      have ht : t = 0 := by norm_num at he; nlinarith [sq_nonneg t]
      subst t
      rfl
    · intro h
      change (x, y, t, u) = ((-1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) at h
      rw [h]
      norm_num [starSphere, Set.mem_inter_iff]
