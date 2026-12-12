import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1

/-! Compare reciprocal sums by indexing both intervals from zero. -/

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1.H1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hab hcd hac hw hne
  change (a : ℕ) ≤ b at hab
  change (c : ℕ) ≤ d at hcd
  change (a : ℕ) ≤ c at hac
  change (d : ℕ) - c ≤ (b : ℕ) - a at hw
  let f (s : ℕ+) (i : ℕ) : ℚ := (((s : ℕ) + i : ℕ) : ℚ)⁻¹
  have offsets (s t : ℕ+) (hst : (s : ℕ) ≤ t) :
      (∑ u ∈ Set.Icc s t, (u⁻¹ : ℚ)) =
        ∑ i ∈ Finset.range ((t : ℕ) - s + 1), f s i := by
    symm
    have hs : 0 < (s : ℕ) := s.property
    refine Finset.sum_bij (fun i _ => (⟨(s : ℕ) + i, by omega⟩ : ℕ+)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      apply Set.mem_toFinset.mpr
      change (s : ℕ) ≤ (s : ℕ) + i ∧ (s : ℕ) + i ≤ t
      omega
    · intro i _ j _ e
      exact Nat.add_left_cancel (congrArg (fun z : ℕ+ => (z : ℕ)) e)
    · intro u hu
      rw [Set.mem_toFinset, Set.mem_Icc] at hu
      change (s : ℕ) ≤ u ∧ (u : ℕ) ≤ t at hu
      refine ⟨(u : ℕ) - s, Finset.mem_range.mpr (by omega), ?_⟩
      exact Subtype.ext (Nat.add_sub_of_le hu.1)
    · intros
      rfl
  dsimp only
  rw [offsets c d hcd, offsets a b hab]
  have ha := a.property
  have hc := c.property
  have mono (m n : ℕ) (h : m ≤ n) :
      ∑ i ∈ Finset.range m, f a i ≤ ∑ i ∈ Finset.range n, f a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (by intros; unfold f; positivity)
  rcases hac.lt_or_eq with h | h
  · refine lt_of_lt_of_le ?_ (mono ((d : ℕ) - c + 1) _ (by omega))
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
    intro i _
    unfold f
    apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.add_lt_add_right h i
  · have e : a = c := Subtype.ext h
    subst c
    have ne : (b : ℕ) ≠ d := fun eq => hne (by rw [show b = d from Subtype.ext eq])
    refine lt_of_lt_of_le ?_ (mono ((d : ℕ) - a + 1 + 1) _ (by omega))
    rw [Finset.sum_range_succ (f a) ((d : ℕ) - a + 1)]
    exact lt_add_of_pos_right _ (by unfold f; positivity)
