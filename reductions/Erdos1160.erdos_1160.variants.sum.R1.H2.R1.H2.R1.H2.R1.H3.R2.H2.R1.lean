import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H2.R1.H3.R2.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H2.R1.H3.R2.H2
-- Credit: @scott-cmd11

/-!
Reduces `Erdos1160...R1.H3.R2.H2` by:
1. Unconditionally proving `4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)` (via Lagrange's
   theorem on `2 ^ m`) and `2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3)` (from
   `¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G`).
2. Splitting the class `≥ 4` 2-groups by the Higman–Sims Frattini-rank window:
   - `H1`: off-peak rank (`Group.rank G ≤ m / 2 ∨ 5 * m / 6 ≤ Group.rank G`), where the naive
     Higman–Sims leading exponent `(1 / 2) d ^ 2 (m - d)` is bounded away from `(2 / 27) m ^ 3`.
   - `H2`: critical rank (`m / 2 < Group.rank G ∧ Group.rank G < 5 * m / 6`), carrying the proved
     bounds `4 ≤ |γ₂(G)|` and `2 ≤ |γ₃(G)|`.
-/

open CategoryTheory Filter Subgroup
open scoped commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1

private lemma card_lcs2_ge_four {m : ℕ} (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ m) (hgt : 2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)) :
    4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) := by
  have hdvd : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∣ 2 ^ m :=
    hG ▸ Subgroup.card_subgroup_dvd_card ((⊤ : Subgroup G).lowerCentralSeries 2)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rw [hk] at hgt ⊢
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k ≤ 1 := by omega
    have : 2 ^ k ≤ 2 := by interval_cases k <;> decide
    omega
  exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)

private lemma card_lcs3_ge_two (G : FiniteGrp.{0})
    (hnc : ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G) :
    2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) := by
  have hex : ∃ x ∈ (⊤ : Subgroup G).lowerCentralSeries 2, x ∉ Subgroup.center G := by
    by_contra h
    push Not at h
    exact hnc h
  obtain ⟨x, hx, hxnc⟩ := hex
  rw [Subgroup.mem_center_iff] at hxnc
  push Not at hxnc
  obtain ⟨y, hy⟩ := hxnc
  have hcomm_mem : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 3 := by
    change ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 2, (⊤ : Subgroup G)⁆
    exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  have hcomm_ne : ⁅x, y⁆ ≠ 1 := by
    intro h1
    apply hy
    have h2 := congrArg (· * y * x) h1
    simp only [commutatorElement_def, one_mul] at h2
    group at h2
    exact h2.symm
  have hnt : Nontrivial ((⊤ : Subgroup G).lowerCentralSeries 3) :=
    ⟨⟨⁅x, y⁆, hcomm_mem⟩, 1, fun h => hcomm_ne (congrArg Subtype.val h)⟩
  exact Finite.one_lt_card_iff_nontrivial.mpr hnt

/-- Off-peak Frattini-rank regime (`Group.rank G ≤ m / 2 ∨ 5 * m / 6 ≤ Group.rank G`). -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  (48 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ center G ∧
      4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) ∧
      m / 7 < Group.rank G ∧ (Group.rank G ≤ m / 2 ∨ 5 * m / 6 ≤ Group.rank G) ∧
      ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ center G}).ncard) ^ 27 *
      2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

/-- Critical Frattini-rank regime (`m / 2 < Group.rank G ∧ Group.rank G < 5 * m / 6`). -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  (48 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ center G ∧
      4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) ∧
      m / 2 < Group.rank G ∧ Group.rank G < 5 * m / 6 ∧
      ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ center G}).ncard) ^ 27 *
      2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with m h₁ h₂
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ center G ∧
      2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      m / 7 < Group.rank G ∧ ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ center G}
  let X₁ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ center G ∧
      4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) ∧
      m / 7 < Group.rank G ∧ (Group.rank G ≤ m / 2 ∨ 5 * m / 6 ≤ Group.rank G) ∧
      ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ center G}
  let X₂ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ center G ∧
      4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) ∧
      m / 2 < Group.rank G ∧ Group.rank G < 5 * m / 6 ∧
      ¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ center G}
  have hX₁ : X₁.Finite :=
    (OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1.finite_order_classes (2 ^ m)).subset
      (by rintro _ ⟨G, ⟨hG, _⟩, rfl⟩; exact ⟨G, hG, rfl⟩)
  have hX₂ : X₂.Finite :=
    (OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1.finite_order_classes (2 ^ m)).subset
      (by rintro _ ⟨G, ⟨hG, _⟩, rfl⟩; exact ⟨G, hG, rfl⟩)
  have hsub : X ⊆ X₁ ∪ X₂ := by
    rintro _ ⟨G, ⟨hG, hcomm, hgt, hrk, hnc⟩, rfl⟩
    have h4 : 4 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) := card_lcs2_ge_four G hG hgt
    have h2' : 2 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) := card_lcs3_ge_two G hnc
    by_cases hoff : Group.rank G ≤ m / 2 ∨ 5 * m / 6 ≤ Group.rank G
    · left; exact ⟨G, ⟨hG, hcomm, h4, h2', hrk, hoff, hnc⟩, rfl⟩
    · right
      push Not at hoff
      exact ⟨G, ⟨hG, hcomm, h4, h2', hoff.1, hoff.2, hnc⟩, rfl⟩
  have hbound : X.ncard ≤ X₁.ncard + X₂.ncard :=
    (Set.ncard_le_ncard hsub (hX₁.union hX₂)).trans (Set.ncard_union_le ..)
  change (48 * X₁.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3) at h₁
  change (48 * X₂.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3) at h₂
  change (24 * X.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)
  by_cases h : 24 * X.ncard ≤ 48 * X₁.ncard
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 27)).trans h₁
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 24 * X.ncard ≤ 48 * X₂.ncard) 27)).trans h₂

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
