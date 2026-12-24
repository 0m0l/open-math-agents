import OMAStatements.S_mse_4815847

/-! Reduction and axis-parallel argument credited to @bigdegenenergy. -/

namespace OMA.R_mse_4815847_R3

open S_mse_4815847 (entries side)

/-- Lines parallel to the symmetry axis, including the constant affine functions
allowed by the statement. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, b = -2 * a →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), Nat.choose p.1 p.2

/-- The remaining orientations. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, b ≠ -2 * a →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), Nat.choose p.1 p.2

private lemma mem_entries_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ entries N ↔ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 := by
  simp only [entries, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Reflection matches every entry on the side away from the axis with an
entry of the same weight on the axis side. The fixed entry `(2, 1)` is extra. -/
theorem axis_parallel : H1 := by
  intro N hN a b c hb hav
  let R : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  let w : ℕ × ℕ → ℕ := fun p => Nat.choose p.1 p.2
  let q : ℕ × ℕ := (2, 1)
  have hq : q ∈ entries N := mem_entries_iff.mpr ⟨hN, by decide, by decide⟩
  have hRq : R q = q := rfl
  have hqval : side a b c q = c := by
    subst b
    norm_num [side, q] <;> ring
  have hc : c ≠ 0 := hqval ▸ hav q hq
  have hRmem (p) (hp : p ∈ entries N) : R p ∈ entries N := by
    obtain ⟨hr, hk, hkr⟩ := mem_entries_iff.mp hp
    apply mem_entries_iff.mpr
    change p.1 ≤ N ∧ 1 ≤ p.1 - p.2 ∧ p.1 - p.2 + 1 ≤ p.1
    omega
  have hRR (p) (hp : p ∈ entries N) : R (R p) = p := by
    obtain ⟨_, _, hkr⟩ := mem_entries_iff.mp hp
    apply Prod.ext
    · rfl
    · change p.1 - (p.1 - p.2) = p.2
      omega
  have hw (p) (hp : p ∈ entries N) : w (R p) = w p := by
    have hkr : p.2 ≤ p.1 := by have := (mem_entries_iff.mp hp).2.2; omega
    exact Nat.choose_symm hkr
  have hval (p) (hp : p ∈ entries N) :
      side a b c (R p) = 2 * c - side a b c p := by
    have hkr : p.2 ≤ p.1 := by have := (mem_entries_iff.mp hp).2.2; omega
    subst b
    change a * (p.1 : ℝ) + (-2 * a) * ((p.1 - p.2 : ℕ) : ℝ) + c = _
    rw [Nat.cast_sub hkr]
    unfold side
    ring
  have compare (S T : Finset (ℕ × ℕ)) (hS : S ⊆ entries N)
      (hST : ∀ p ∈ S, R p ∈ T) (hqT : q ∈ T) (hqS : q ∉ S) :
      (∑ p ∈ S, w p) < ∑ p ∈ T, w p := by
    have hinj : Set.InjOn R (↑S : Set (ℕ × ℕ)) := by
      intro p hp p' hp' he
      have he' := congrArg R he
      rwa [hRR p (hS hp), hRR p' (hS hp')] at he'
    have hsum : ∑ p ∈ S.image R, w p = ∑ p ∈ S, w p := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun p hp => hw p (hS hp))
    have hsub : S.image R ⊆ T := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact hST p hp
    have hmiss : q ∉ S.image R := by
      intro hz
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hz
      have hpq : p = q := (hRR p (hS hp)).symm.trans ((congrArg R he).trans hRq)
      exact hqS (hpq ▸ hp)
    rw [← hsum]
    exact Finset.sum_lt_sum_of_subset hsub hqT hmiss (by decide) (fun _ _ _ => Nat.zero_le _)
  let P := (entries N).filter (fun p => 0 < side a b c p)
  let M := (entries N).filter (fun p => side a b c p < 0)
  change (∑ p ∈ P, w p) ≠ ∑ p ∈ M, w p
  rcases lt_or_gt_of_ne hc with hn | hp
  · refine ne_of_lt (compare P M (Finset.filter_subset _ _) ?_ ?_ ?_)
    · intro p h
      obtain ⟨he, hs⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hRmem p he, by rw [hval p he]; linarith⟩
    · exact Finset.mem_filter.mpr ⟨hq, hqval.symm ▸ hn⟩
    · intro h
      exact (not_lt_of_gt hn) (hqval ▸ (Finset.mem_filter.mp h).2)
  · refine ne_of_gt (compare M P (Finset.filter_subset _ _) ?_ ?_ ?_)
    · intro p h
      obtain ⟨he, hs⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hRmem p he, by rw [hval p he]; linarith⟩
    · exact Finset.mem_filter.mpr ⟨hq, hqval.symm ▸ hp⟩
    · intro h
      exact (not_lt_of_gt hp) (hqval ▸ (Finset.mem_filter.mp h).2)

theorem main : H1 → H2 → type_of% @OMA.S_mse_4815847.main := by
  intro h1 h2 N hN a b c hav
  by_cases hb : b = -2 * a
  · exact h1 N hN a b c hb hav
  · exact h2 N hN a b c hb hav

end OMA.R_mse_4815847_R3
