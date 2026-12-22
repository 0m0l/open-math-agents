import OMAStatements.S_arxiv_2006_04927

open OMA.S_arxiv_2006_04927

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  classical
  intro a ha₀ ha₁
  have hgap : 0 < 1 - a := sub_pos.mpr ha₁
  refine ⟨(1 - a) ^ 2 / 8, 4, by positivity, by norm_num, ?_⟩
  intro g hg
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hag₀ : 0 ≤ a * (g : ℝ) := mul_nonneg ha₀ hg₀
  have hag₁ : a * (g : ℝ) ≤ g := mul_le_of_le_one_left hg₀ ha₁.le
  let x₀ : ℝ := (1 + a) * (g : ℝ) / 2
  let y₀ : ℝ := (1 - a) * (g : ℝ) / 4
  have hx₀ : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hy₀ : 0 ≤ y₀ := by dsimp [y₀]; positivity
  have hxg : ⌈x₀⌉₊ ≤ g := Nat.ceil_le.mpr (by dsimp [x₀]; linarith)
  have hyg : ⌈y₀⌉₊ ≤ g := Nat.ceil_le.mpr (by dsimp [y₀]; linarith)
  let rect := Finset.Icc ⌈x₀⌉₊ g ×ˢ Finset.range ⌈y₀⌉₊
  have hrect : rect.card ≤ latticeCount a g := by
    unfold latticeCount
    apply Finset.card_le_card
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hxmin, hxmax⟩ := Finset.mem_Icc.mp hx
    have hymax := Finset.mem_range.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hxmax)
    · exact Finset.mem_range.mpr (hymax.trans_le (hyg.trans (Nat.le_succ g)))
    · have hxreal : x₀ ≤ (x : ℝ) := Nat.ceil_le.mp hxmin
      have hyreal : (y : ℝ) < y₀ := Nat.lt_ceil.mp hymax
      dsimp [x₀, y₀] at hxreal hyreal
      change 2 * (y : ℝ) < (x : ℝ) - a * (g : ℝ)
      linarith
  have hwidth : (g : ℝ) - x₀ ≤ ((g + 1 - ⌈x₀⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hxg.trans (Nat.le_succ g)), Nat.cast_succ]
    linarith [Nat.ceil_lt_add_one hx₀]
  constructor
  · calc
      (1 - a) ^ 2 / 8 * (g : ℝ) ^ 2 = ((g : ℝ) - x₀) * y₀ := by
        dsimp [x₀, y₀]
        ring
      _ ≤ ((g + 1 - ⌈x₀⌉₊ : ℕ) : ℝ) * (⌈y₀⌉₊ : ℝ) :=
        mul_le_mul hwidth (Nat.le_ceil y₀) hy₀ (Nat.cast_nonneg _)
      _ = (rect.card : ℝ) := by
        simp only [rect, Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.cast_mul]
      _ ≤ (latticeCount a g : ℝ) := by exact_mod_cast hrect
  · have hcard : latticeCount a g ≤ (g + 1) * (g + 1) := by
      unfold latticeCount
      simpa only [Finset.card_product, Finset.card_range] using
        (Finset.card_filter_le (Finset.range (g + 1) ×ˢ Finset.range (g + 1))
          (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g))
    have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hg.ne')
    calc
      (latticeCount a g : ℝ) ≤ ((g : ℝ) + 1) * ((g : ℝ) + 1) := by exact_mod_cast hcard
      _ ≤ (2 * (g : ℝ)) * (2 * (g : ℝ)) := by gcongr <;> linarith
      _ = 4 * (g : ℝ) ^ 2 := by ring
