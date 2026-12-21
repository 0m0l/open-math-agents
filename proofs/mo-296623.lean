import OMAStatements.S_mo_296623

open OMA.S_mo_296623

lemma rankKS_nonneg (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : 0 ≤ rankKS a b π := by
  unfold rankKS
  exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (abs_nonneg _)

lemma rankKS_le_one (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : rankKS a b π ≤ 1 := by
  unfold rankKS
  apply Finset.sup'_le
  intro k _
  have h1 : ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h2 : ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h3 : (0:ℝ) ≤ ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a := by positivity
  have h4 : (0:ℝ) ≤ ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b := by positivity
  rw [abs_le]; constructor <;> linarith

lemma rankKS_one (a b : ℕ) (ha : 0 < a) : rankKS a b 1 = 1 := by
  apply le_antisymm (rankKS_le_one a b 1)
  unfold rankKS
  apply Finset.le_sup'_of_le _ (Finset.mem_univ ⟨a, by omega⟩)
  have e1 : (Finset.univ.filter fun i : Fin a => ((1 : Equiv.Perm (Fin (a+b))) (i.castAdd b)).val < a) = Finset.univ := by
    ext i; simp
  have e2 : (Finset.univ.filter fun j : Fin b => ((1 : Equiv.Perm (Fin (a+b))) (j.natAdd a)).val < a) = ∅ := by
    ext j; simp
  simp only [e1, e2]
  have : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [this]

lemma maxKS_le_iff (a b n : ℕ) (hn : 0 < n) (ω : Fin n → Equiv.Perm (Fin (a+b))) (x : ℝ) :
    maxKS a b n ω ≤ x ↔ ∀ i, rankKS a b (ω i) ≤ x := by
  unfold maxKS
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have := h ⟨i.val, by omega⟩ (Finset.mem_univ _)
    simpa [i.isLt] using this
  · intro h i _
    split_ifs with hi
    · exact h _
    · exact (rankKS_nonneg a b (ω ⟨0, hn⟩)).trans (h _)

lemma part1 (a b n : ℕ) (hn : 0 < n) (x : ℝ) :
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b))) =
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n := by
  have e : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x) =
      Fintype.piFinset (fun _ => Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x) := by
    ext ω; simp [maxKS_le_iff a b n hn]
  rw [e, Fintype.card_piFinset, div_pow]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  intro a b ha hb
  refine ⟨fun n hn x => part1 a b n hn x, fun x => ?_⟩
  set p := (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (a+b)))) with hp
  have hev : (fun n : ℕ => p ^ n) =ᶠ[Filter.atTop] (fun n : ℕ =>
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (part1 a b n hn x).symm
  refine Filter.Tendsto.congr' hev ?_
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (a+b))) := by exact_mod_cast Fintype.card_pos
  split_ifs with hx
  · apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · rw [hp, div_lt_one hc]
      norm_cast
      apply Finset.card_lt_card
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have := h (Finset.mem_univ (1 : Equiv.Perm (Fin (a+b))))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankKS_one a b ha] at this
      linarith
  · have : p = 1 := by
      rw [hp, div_eq_one_iff_eq hc.ne']
      norm_cast
      rw [Finset.filter_true_of_mem (fun π _ => (rankKS_le_one a b π).trans (not_lt.mp hx))]
      rfl
    rw [this]; simp
