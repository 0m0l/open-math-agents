import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1

-- Reduction Erdos40.erdos_40.variants.weaker.R1.H2.R1.H2.R1 of step Erdos40.erdos_40.variants.weaker.R1.H2.R1.H2
-- Credit: @EN1AK

open Filter Real Set AdditiveCombinatorics

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1

/-- For odd saturated sums, the least first coordinates of their representations
form a negligible deletion set. -/
def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Odd m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

/-- The corresponding estimate for even saturated sums. -/
def H2 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 2 * g) →
    ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
        (fun n ↦ (({x : ℕ | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 n).ncard : ℝ)))) →
    (fun n : ℕ ↦ ((({x : ℕ | ∃ m : ℕ, Even m ∧ sumRep A m = 2 * g ∧
      ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
        ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z} ∩ Icc 1 n).ncard : ℝ))) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))

lemma exists_least_rep {A : Set ℕ} {n : ℕ} (hn : 0 < sumRep A n) :
    ∃ x y : ℕ, x + y = n ∧ x ∈ A ∧ y ∈ A ∧
      ∀ z w : ℕ, z + w = n → z ∈ A → w ∈ A → x ≤ z := by
  classical
  have hex : ∃ x : ℕ, ∃ y : ℕ, x + y = n ∧ x ∈ A ∧ y ∈ A := by
    rw [sumRep_def] at hn
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hn
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2⟩
  obtain ⟨y, hxy, hx, hy⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, y, hxy, hx, hy, ?_⟩
  intro z w hzw hz hw
  exact Nat.find_min' hex ⟨w, hzw, hz, hw⟩

lemma sumRep_lt_of_deleted {A B : Set ℕ} (hBA : B ⊆ A) {x y n : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y = n) (hxB : x ∉ B) :
    sumRep B n < sumRep A n := by
  classical
  rw [sumRep_def, sumRep_def]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hBA hp.2.1, hBA hp.2.2⟩
  · intro heq
    have hpA : (x, y) ∈ (_root_.Finset.HasAntidiagonal.antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A) := by
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨hxy, hx, hy⟩
    have hpB : (x, y) ∈ (_root_.Finset.HasAntidiagonal.antidiagonal n).filter
        (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B) := by
      rw [heq]
      exact hpA
    simp only [Finset.mem_filter] at hpB
    exact hxB hpB.2.1

lemma littleO_ncard_union {D E : Set ℕ}
    (hD : (fun n : ℕ ↦ ((D ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ)))
    (hE : (fun n : ℕ ↦ ((E ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))) :
    (fun n : ℕ ↦ (((D ∪ E) ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hD hE ⊢
  intro c hc
  filter_upwards [hD (half_pos hc), hE (half_pos hc)] with n hDn hEn
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hDn hEn ⊢
  have hcard : ((D ∪ E) ∩ Icc 1 n).ncard ≤
      (D ∩ Icc 1 n).ncard + (E ∩ Icc 1 n).ncard := by
    rw [Set.union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  calc
    (((D ∪ E) ∩ Icc 1 n).ncard : ℝ) ≤
        (((D ∩ Icc 1 n).ncard + (E ∩ Icc 1 n).ncard : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ = ((D ∩ Icc 1 n).ncard : ℝ) + ((E ∩ Icc 1 n).ncard : ℝ) := by norm_num
    _ ≤ c / 2 * √(n : ℝ) + c / 2 * √(n : ℝ) := add_le_add hDn hEn
    _ = c * √(n : ℝ) := by ring

lemma sqrt_bigO_diff_of_littleO {A D : Set ℕ}
    (hA : (fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((A ∩ Icc 1 n).ncard : ℝ)))
    (hD : (fun n : ℕ ↦ ((D ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ))) :
    (fun n : ℕ ↦ √(n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (((A \ D) ∩ Icc 1 n).ncard : ℝ)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hA
  let K : ℝ := max 1 |C|
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCK : C ≤ K := (le_abs_self C).trans (le_max_right _ _)
  have hCK' : ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) ≤ K * ((A ∩ Icc 1 n).ncard : ℝ) := by
    filter_upwards [hC] with n hn
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _))
  have hDsmall : ∀ᶠ n : ℕ in atTop,
      ((D ∩ Icc 1 n).ncard : ℝ) ≤ (2 : ℝ)⁻¹ * ((A ∩ Icc 1 n).ncard : ℝ) := by
    filter_upwards [hCK', (Asymptotics.isLittleO_iff.mp hD)
      (show 0 < (2 * K)⁻¹ by positivity)] with n hAn hDn
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hDn
    calc
      ((D ∩ Icc 1 n).ncard : ℝ) ≤ (2 * K)⁻¹ * √(n : ℝ) := hDn
      _ ≤ (2 * K)⁻¹ * (K * ((A ∩ Icc 1 n).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hAn (by positivity)
      _ = (2 : ℝ)⁻¹ * ((A ∩ Icc 1 n).ncard : ℝ) := by
        field_simp
        <;> ring
  apply Asymptotics.IsBigO.of_bound (2 * K)
  filter_upwards [hCK', hDsmall] with n hAn hDn
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcard : (A ∩ Icc 1 n).ncard ≤
      (D ∩ Icc 1 n).ncard + ((A \ D) ∩ Icc 1 n).ncard := by
    have hsub : A ∩ Icc 1 n ⊆ (D ∩ Icc 1 n) ∪ ((A \ D) ∩ Icc 1 n) := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hx.2⟩
      · exact Or.inr ⟨⟨hx.1, hxD⟩, hx.2⟩
    exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  have hcard' : ((A ∩ Icc 1 n).ncard : ℝ) ≤
      ((D ∩ Icc 1 n).ncard : ℝ) + (((A \ D) ∩ Icc 1 n).ncard : ℝ) := by
    exact_mod_cast hcard
  have hAcard : ((A ∩ Icc 1 n).ncard : ℝ) ≤
      2 * (((A \ D) ∩ Icc 1 n).ncard : ℝ) := by linarith
  calc
    √(n : ℝ) ≤ K * ((A ∩ Icc 1 n).ncard : ℝ) := hAn
    _ ≤ K * (2 * (((A \ D) ∩ Icc 1 n).ncard : ℝ)) :=
      mul_le_mul_of_nonneg_left hAcard hK.le
    _ = 2 * K * (((A \ D) ∩ Icc 1 n).ncard : ℝ) := by ring

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1.H2 := by
  intro hOdd hEven g hg A hcap hA hnos
  let DO : Set ℕ := {x : ℕ | ∃ m : ℕ, Odd m ∧ sumRep A m = 2 * g ∧
    ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
      ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z}
  let DE : Set ℕ := {x : ℕ | ∃ m : ℕ, Even m ∧ sumRep A m = 2 * g ∧
    ∃ y : ℕ, x + y = m ∧ x ∈ A ∧ y ∈ A ∧
      ∀ z w : ℕ, z + w = m → z ∈ A → w ∈ A → x ≤ z}
  have hDO : (fun n : ℕ ↦ ((DO ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ)) := by
    dsimp only [DO]
    exact hOdd g hg A hcap hA hnos
  have hDE : (fun n : ℕ ↦ ((DE ∩ Icc 1 n).ncard : ℝ)) =o[atTop]
      (fun n : ℕ ↦ √(n : ℝ)) := by
    dsimp only [DE]
    exact hEven g hg A hcap hA hnos
  refine ⟨A \ (DO ∪ DE), Set.diff_subset, ?_,
    sqrt_bigO_diff_of_littleO hA (littleO_ncard_union hDO hDE)⟩
  intro n
  by_contra! hn
  have hle : sumRep (A \ (DO ∪ DE)) n ≤ sumRep A n :=
    OMA.R_Erdos40_erdos_40_variants_weaker_R1.sumRep_mono_set Set.diff_subset n
  have hAn : sumRep A n = 2 * g := by
    have := hcap n
    omega
  have hBn : sumRep (A \ (DO ∪ DE)) n = 2 * g := by omega
  obtain ⟨x, y, hxy, hx, hy, hmin⟩ := exists_least_rep (A := A) (n := n) (by omega)
  have hxdel : x ∈ DO ∪ DE := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact Or.inr ⟨n, heven, hAn, y, hxy, hx, hy, hmin⟩
    · exact Or.inl ⟨n, hodd, hAn, y, hxy, hx, hy, hmin⟩
  have hxB : x ∉ A \ (DO ∪ DE) := fun hxB ↦ hxB.2 hxdel
  have hlt := sumRep_lt_of_deleted (A := A) (B := A \ (DO ∪ DE))
    Set.diff_subset hx hy hxy hxB
  omega

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H2_R1_H2_R1
