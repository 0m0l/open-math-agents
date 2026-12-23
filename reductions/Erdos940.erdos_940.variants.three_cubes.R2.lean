import FormalConjectures.ErdosProblems.«940»

/-! # Erdős Problem 940: reduction to three distinct positive cubes -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos940_erdos_940_variants_three_cubes_R2

open Filter
open scoped Topology

private theorem density_zero_of_cover {A B C : Set ℕ} (h : C ⊆ A ∪ B)
    (ha : A.HasDensity 0) (hb : B.HasDensity 0) : C.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat] at ha hb ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ha.add hb) (fun n => by positivity) (fun n => ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  have hs : C ∩ Set.Iio n ⊆ (A ∩ Set.Iio n) ∪ (B ∩ Set.Iio n) := by
    intro x hx
    rcases h hx.1 with hA | hB
    · exact Or.inl ⟨hA, hx.2⟩
    · exact Or.inr ⟨hB, hx.2⟩
  exact (Set.ncard_le_ncard hs (((Set.finite_Iio n).inter_of_right A).union
    ((Set.finite_Iio n).inter_of_right B))).trans (Set.ncard_union_le _ _)

private theorem multiset_split (S : Multiset ℕ) :
    S = 0 ∨ ∃ a T, S = a ::ₘ T :=
  Multiset.induction_on S (Or.inl rfl) (fun a T _ => Or.inr ⟨a, T, rfl⟩)

private theorem padded_triple {n : ℕ} {S : Multiset ℕ} (hS : S.card ≤ 3)
    (hn : n = (S.map (· ^ 3)).sum) :
    ∃ a b c : ℕ, n = a ^ 3 + b ^ 3 + c ^ 3 := by
  rcases multiset_split S with rfl | ⟨a, T, rfl⟩
  · exact ⟨0, 0, 0, by simpa using hn⟩
  rcases multiset_split T with rfl | ⟨b, U, rfl⟩
  · exact ⟨a, 0, 0, by simpa using hn⟩
  rcases multiset_split U with rfl | ⟨c, V, rfl⟩
  · exact ⟨a, b, 0, by simpa using hn⟩
  have hV : V.card = 0 := by
    simp only [Multiset.card_cons] at hS
    omega
  have hzero : V = 0 := Multiset.card_eq_zero.mp hV
  subst V
  exact ⟨a, b, c, by simpa [add_assoc] using hn⟩

/-- Density zero for sums with at most two distinct positive bases. The first
form allows zeros; the second accounts for a repeated base among three terms.
For N > 0, each base of a sum below N is less than N^(1/3). There are two
forms, so the count is at most 2 ⌈N^(1/3)⌉², which is o(N). -/
def H1 : Prop :=
  {n : ℕ | ∃ a b : ℕ, n = a ^ 3 + b ^ 3 ∨ n = a ^ 3 + a ^ 3 + b ^ 3}.HasDensity 0

/-- Density zero for sums of three pairwise distinct positive cubes. -/
def H2 : Prop :=
  {n : ℕ | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ n = a ^ 3 + b ^ 3 + c ^ 3}.HasDensity 0

theorem main : H1 → H2 → type_of% @Erdos940.erdos_940.variants.three_cubes := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  refine density_zero_of_cover ?_ h1 h2
  rintro n ⟨S, hS, hn⟩
  obtain ⟨a, b, c, rfl⟩ := padded_triple hS hn
  by_cases ha : a = 0
  · exact Or.inl ⟨b, c, Or.inl (by simp [ha])⟩
  by_cases hb : b = 0
  · exact Or.inl ⟨a, c, Or.inl (by simp [hb])⟩
  by_cases hc : c = 0
  · exact Or.inl ⟨a, b, Or.inl (by simp [hc])⟩
  by_cases hab : a = b
  · exact Or.inl ⟨a, c, Or.inr (by rw [← hab])⟩
  by_cases hac : a = c
  · exact Or.inl ⟨a, b, Or.inr (by rw [← hac]; ac_rfl)⟩
  by_cases hbc : b = c
  · exact Or.inl ⟨b, a, Or.inr (by rw [← hbc]; ac_rfl)⟩
  exact Or.inr ⟨a, b, c, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
    Nat.pos_of_ne_zero hc, hab, hac, hbc, rfl⟩

end OMA.R_Erdos940_erdos_940_variants_three_cubes_R2
