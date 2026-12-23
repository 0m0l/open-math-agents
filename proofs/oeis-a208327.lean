import OMAStatements.S_oeis_a208327
import Mathlib



open OMA.S_oeis_a208327

theorem h25pi (q : ℚ) : Real.pi ≠ q := fun h => irrational_pi ⟨q, h.symm⟩

theorem h25sin (m : ℕ) (hm : 0 < m) : Real.sin m ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k hk
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hk; exact (Nat.cast_pos.mpr hm).ne hk
  apply h25pi ((m : ℚ) / k)
  push_cast
  field_simp
  linarith

theorem h25cos (x : ℝ) (q : ℚ) (hx : x = q) (hq : q ≠ 0) : Real.cos x ≠ 0 := by
  rw [Real.cos_ne_zero_iff]
  intro k hk
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by
    have : (2 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  apply h25pi (2 * q / (2 * k + 1))
  push_cast
  field_simp
  linarith

theorem h25facts (m : ℕ) (hm : 0 < m) :
    0 < |Real.cos m| ∧ |Real.cos m| < 1 ∧ 0 < |Real.sin m| ∧ |Real.sin m| < 1 ∧
      |Real.sin m| ≠ |Real.cos m| ∧
      (0 < Real.cos (2 * (m : ℝ)) ↔ |Real.sin m| < |Real.cos m|) := by
  have hs := h25sin m hm
  have hc := h25cos (m : ℝ) (m : ℚ) (by push_cast; rfl) (by exact_mod_cast hm.ne')
  have hc2 := h25cos (2 * (m : ℝ)) (2 * m : ℚ) (by push_cast; rfl) (by positivity)
  have pyth := Real.sin_sq_add_cos_sq (m : ℝ)
  have hcos2 : Real.cos (2 * (m : ℝ)) = |Real.cos m| ^ 2 - |Real.sin m| ^ 2 := by
    rw [Real.cos_two_mul, sq_abs, sq_abs]; nlinarith [pyth]
  have a1 : 0 < |Real.cos m| := abs_pos.mpr hc
  have a3 : 0 < |Real.sin m| := abs_pos.mpr hs
  have pyth' : |Real.sin m| ^ 2 + |Real.cos m| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact pyth
  refine ⟨a1, ?_, a3, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · intro h
    apply hc2
    rw [hcos2, h]; ring
  · rw [hcos2]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a208327.main := by
  intro n hn
  obtain ⟨c1, c2, s1, s2, hne, hiff⟩ := h25facts n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : {j : ℕ | 0 < j ∧ f j < f n} = ↑(Finset.Ioo 0 n) := by
    ext j
    simp only [Set.mem_setOf_eq, Finset.coe_Ioo, Set.mem_Ioo, f]
    constructor
    · rintro ⟨hj, hlt⟩
      refine ⟨hj, ?_⟩
      by_contra hjn
      push Not at hjn
      have hjR : (n : ℝ) ≤ j := by exact_mod_cast hjn
      rcases eq_or_lt_of_le hjn with h | h
      · subst h; exact lt_irrefl _ hlt
      · have hjR' : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [abs_nonneg (Real.cos (j : ℝ))]
    · rintro ⟨hj, hjn⟩
      refine ⟨hj, ?_⟩
      have := (h25facts j hj).2.1
      have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
      linarith
  have hB : {k : ℕ | 0 < k ∧ g k < f n} =
      ↑(Finset.Ioo 0 n) ∪ (if 0 < Real.cos (2 * (n : ℝ)) then {n} else ∅) := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_union, Finset.coe_Ioo, Set.mem_Ioo, g, f]
    constructor
    · rintro ⟨hk, hlt⟩
      rcases lt_trichotomy k n with h | h | h
      · exact Or.inl ⟨hk, h⟩
      · subst h
        right
        rw [if_pos (hiff.mpr (by linarith))]
        rfl
      · have hkR : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith [abs_nonneg (Real.sin (k : ℝ))]
    · rintro (⟨hk, hkn⟩ | h)
      · refine ⟨hk, ?_⟩
        have := (h25facts k hk).2.2.2.1
        have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
        linarith
      · split_ifs at h with hc
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact ⟨hn, by linarith [hiff.mp hc]⟩
        · exact absurd h (Set.notMem_empty _)
  refine ⟨?_, ?_⟩
  · intro h
    simp only [f, g] at h
    exact hne (by linarith)
  · rw [hA, hB, Set.ncard_coe_finset, Nat.card_Ioo]
    split_ifs with hc
    · rw [Set.ncard_union_eq, Set.ncard_coe_finset, Nat.card_Ioo, Set.ncard_singleton]
      · omega
      · rw [Set.disjoint_singleton_right]; simp
    · rw [Set.union_empty, Set.ncard_coe_finset, Nat.card_Ioo]
      omega
