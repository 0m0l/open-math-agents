import OMAStatements.S_arxiv_2009_05864
import Mathlib

open OMA.S_arxiv_2009_05864

lemma OMA.arxiv_2009_05864_one_mem (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

lemma OMA.arxiv_2009_05864_sub (n : ℕ) : endpoints n ⊆ cantorSet := by
  induction n with
  | zero =>
    intro x hx
    rcases hx with rfl | rfl
    · exact zero_mem_cantorSet
    · exact Set.mem_iInter.mpr OMA.arxiv_2009_05864_one_mem
  | succ n ih =>
    intro x hx
    rw [cantorSet_eq_union_halves]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨y, ih hy, rfl⟩
    · exact Or.inr ⟨y, ih hy, rfl⟩

lemma OMA.arxiv_2009_05864_approx (n : ℕ) :
    ∀ x ∈ preCantorSet n, ∃ p ∈ endpoints n, |x - p| ≤ (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨0, by simp [endpoints], ?_⟩
    simp only [preCantorSet_zero, Set.mem_Icc] at hx
    rw [sub_zero, abs_of_nonneg hx.1]
    simpa using hx.2
  | succ n ih =>
    intro x hx
    rw [preCantorSet_succ] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨p, hp, hd⟩ := ih y hy
      refine ⟨p / 3, Or.inl ⟨p, hp, rfl⟩, ?_⟩
      have : y / 3 - p / 3 = (y - p) / 3 := by ring
      rw [this, abs_div, pow_succ]
      norm_num
      nlinarith [abs_nonneg (y - p)]
    · obtain ⟨p, hp, hd⟩ := ih y hy
      refine ⟨(2 + p) / 3, Or.inr ⟨p, hp, rfl⟩, ?_⟩
      have : (2 + y) / 3 - (2 + p) / 3 = (y - p) / 3 := by ring
      rw [this, abs_div, pow_succ]
      norm_num
      nlinarith [abs_nonneg (y - p)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05864.main := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.iUnion_subset OMA.arxiv_2009_05864_sub) isClosed_cantorSet
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    obtain ⟨p, hp, hd⟩ := OMA.arxiv_2009_05864_approx n x (Set.mem_iInter.mp hx n)
    refine ⟨p, Set.mem_iUnion.mpr ⟨n, hp⟩, ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hd hn
