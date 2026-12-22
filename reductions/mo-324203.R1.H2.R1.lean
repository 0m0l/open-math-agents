import OMAReductions.R_mo_324203_R1

/-! A fixed size offset gives a large copy of every family inside an interior interval.
A positive adjacent count-ratio limit controls the loss caused by the offset. Credit: @parton69
with Codex (gpt-6.2-sol), following the canonical tower graph of @journeyseeker29-dotcom. -/

open Set Filter Finset
open scoped Topology

namespace OMA.R_mo_324203_R1_H2_R1

open OMA.S_mo_324203

/-- The ratio of the numbers of distinct functions at consecutive sizes has a positive limit. -/
def H1 : Prop :=
  ∃ ell : ℝ, 0 < ell ∧ Tendsto (fun n => ((SFinset n).card : ℝ) /
    (SFinset (n + 1)).card) atTop (𝓝 ell)

/-- Every interior interval contains at least one full smaller family after a fixed shift in size. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1/2 < a → a < b → b < 1 → ∃ k : ℕ, ∀ n : ℕ,
    (SFinset n).card ≤ ((SFinset (n + k)).filter
      (fun f => a < integral01 f ∧ integral01 f ≤ b)).card

/-- The empirical count below a cut is the cardinality of the corresponding tower subfamily. -/
theorem cut_count (m : ℕ) (u : ℝ) :
    (sortedIntegrals m).countP (fun x => decide (x ≤ u)) =
      ((SFinset m).filter (fun f => integral01 f ≤ u)).card := by
  rw [← Multiset.coe_countP (p := fun x : ℝ => x ≤ u), sortedIntegrals, Multiset.sort_eq,
    Multiset.countP_map]
  rfl

private theorem interval_count_add (m : ℕ) {a b : ℝ} (ab : a < b) :
    ((SFinset m).filter (fun f => integral01 f ≤ a)).card +
      ((SFinset m).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)).card =
      ((SFinset m).filter (fun f => integral01 f ≤ b)).card := by
  classical
  let S₁ := (SFinset m).filter (fun f => integral01 f ≤ a)
  let S₂ := (SFinset m).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)
  have disjoint : Disjoint S₁ S₂ := by
    apply Finset.disjoint_left.mpr
    intro f h₁ h₂
    exact (not_lt_of_ge (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2.1
  have covers : S₁ ∪ S₂ = (SFinset m).filter (fun f => integral01 f ≤ b) := by
    ext f
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hf, hu⟩ | ⟨hf, _, hu⟩)
      · exact ⟨hf, hu.trans ab.le⟩
      · exact ⟨hf, hu⟩
    · rintro ⟨hf, hu⟩
      by_cases hl : integral01 f ≤ a
      · exact Or.inl ⟨hf, hl⟩
      · exact Or.inr ⟨hf, lt_of_not_ge hl, hu⟩
  rw [← covers, Finset.card_union_of_disjoint disjoint]

theorem fixed_ratio_tendsto {a : ℕ → ℝ} {ell : ℝ} (pos : 0 < ell)
    (lim : Tendsto (fun n => a n / a (n + 1)) atTop (𝓝 ell)) (k : ℕ) :
    Tendsto (fun n => a n / a (n + k)) atTop (𝓝 (ell ^ k)) := by
  have nonzero : ∀ᶠ n in atTop, a n ≠ 0 := (lim.eventually_const_lt pos).mono (fun n hn ha => by
    rw [ha, zero_div] at hn
    exact (lt_irrefl (0 : ℝ)) hn)
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    apply tendsto_const_nhds.congr'
    exact nonzero.mono (fun _ hn => (div_self hn).symm)
  | succ k ih =>
    have shift : Tendsto (fun n => a (n + k) / a ((n + k) + 1)) atTop (𝓝 ell) :=
      lim.comp (tendsto_add_atTop_nat k)
    rw [pow_succ]
    apply (ih.mul shift).congr'
    filter_upwards [(tendsto_add_atTop_nat k).eventually nonzero,
      (tendsto_add_atTop_nat (k + 1)).eventually nonzero] with n hz hz'
    change (a n / a (n + k)) * (a (n + k) / a ((n + k) + 1)) = a n / a ((n + k) + 1)
    field_simp

theorem main : H1 → H2 → OMA.R_mo_324203_R1.H2 := by
  intro count interval a b ha ab hb
  obtain ⟨ell, pos, lim⟩ := count
  obtain ⟨k, embed⟩ := interval a b ha ab hb
  have power : 0 < ell ^ k := pow_pos pos k
  let δ := ell ^ k / 2
  have mass := (fixed_ratio_tendsto pos lim k).eventually_const_le (show δ < ell ^ k by
    dsimp [δ]
    linarith)
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp mass
  refine eventually_atTop.mpr ⟨N + k, fun m hm => ?_⟩
  have hk : (m - k) + k = m := by omega
  have ratioN := hN (m - k) (by omega)
  rw [hk] at ratioN
  have hcard := embed (m - k)
  rw [hk] at hcard
  have split := interval_count_add m ab
  have len : (sortedIntegrals m).length = (SFinset m).card := by
    simp only [sortedIntegrals, Multiset.length_sort, Multiset.card_map, Finset.card]
  rw [cut_count, cut_count, len, ← sub_div, ← split, Nat.cast_add, add_sub_cancel_left]
  exact ratioN.trans <| div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end OMA.R_mo_324203_R1_H2_R1
