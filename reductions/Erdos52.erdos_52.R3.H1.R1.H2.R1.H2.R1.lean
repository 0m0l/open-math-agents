import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1

/-!
# Light product fibres in the few-sums regime

Let `N = |A|` and, for an ordered pair `p ∈ A ×ˢ A`, let `F(p)` be the number of
ordered pairs of `A ×ˢ A` with the same product. If at least an eighth of the
pairs satisfy `F(p) ^ m ≤ N`, a fibre count gives `N ^ (2m-1) ≤ (8 |A * A|) ^ m`.
That case is proved below with `D = 8`. In the remaining case more than seven
eighths of the pairs lie in heavy product fibres. That case is split by which of
`|A + A|` and `|A * A|` is larger.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise

/-- Heavy product fibres when products do not outnumber sums. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A * A).card ≤ (A + A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

/-- Heavy product fibres when products outnumber sums. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A + A).card < (A * A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

/-- A dense family of elements in light fibres of a map with few values. -/
theorem dense_light_moment {α β : Type*} [DecidableEq β]
    (U : Finset α) (f : α → β) {m N M : ℕ} (hm : 1 ≤ m) (hn : 0 < N)
    (hlabels : (U.image f).card ≤ M)
    (hdense : N ^ 2 ≤ 8 * (U.filter (fun p =>
      ((U.filter (fun q => f q = f p)).card) ^ m ≤ N)).card) :
    N ^ (2 * m - 1) ≤ (8 * M) ^ m := by
  let F (z : β) := (U.filter (fun q => f q = z)).card
  let L := U.filter (fun p => F (f p) ^ m ≤ N)
  change N ^ 2 ≤ 8 * L.card at hdense
  have hl : L.Nonempty := card_pos.mp (by
    have hd : 0 < N ^ 2 := pow_pos hn _
    omega)
  obtain ⟨p, hp, hmax⟩ := L.exists_max_image (fun q => F (f q)) hl
  let B := F (f p)
  have hb : B ^ m ≤ N := (mem_filter.mp hp).2
  have partition : L.card = ∑ z ∈ L.image f, (L.filter (fun q => f q = z)).card :=
    card_eq_sum_card_fiberwise (fun q hq => mem_image_of_mem _ hq)
  have fiber (z : β) (hz : z ∈ L.image f) : (L.filter (fun q => f q = z)).card ≤ B := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    have subset : L ⊆ U := filter_subset _ _
    exact (card_le_card (filter_subset_filter _ subset)).trans (hmax _ hq)
  have labels : (L.image f).card ≤ M :=
    (card_le_card (image_subset_image (filter_subset _ _))).trans hlabels
  have count : L.card ≤ M * B := by
    rw [partition]
    calc
      _ ≤ ∑ _ ∈ L.image f, B := sum_le_sum fiber
      _ = (L.image f).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ labels
  have bound : N ^ 2 ≤ (8 * M) * B :=
    hdense.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 8 count)
  have raised : N ^ (2 * m) ≤ (8 * M) ^ m * N := by
    calc
      _ = (N ^ 2) ^ m := by rw [pow_mul]
      _ ≤ ((8 * M) * B) ^ m := Nat.pow_le_pow_left bound m
      _ = (8 * M) ^ m * B ^ m := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  have exponent : 2 * m = (2 * m - 1) + 1 := by omega
  rw [exponent, pow_succ] at raised
  exact Nat.le_of_mul_le_mul_right raised hn

/-- The light-fibre case of the few-sums regime, with constant `8`. -/
theorem light_case (A : Finset ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hlight : A.card ^ 2 ≤ 8 * ((A ×ˢ A).filter (fun p =>
      ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m ≤ A.card)).card) :
    A.card ^ (2 * m - 1) ≤ (8 * (A * A).card) ^ m := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  · refine dense_light_moment (A ×ˢ A) (fun p : ℕ × ℕ => p.1 * p.2) hm hpos ?_ hlight
    refine card_le_card ?_
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact mul_mem_mul h1 h2

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨D₁, hD₁, k₁⟩ := h₁ m hm
  obtain ⟨D₂, hD₂, k₂⟩ := h₂ m hm
  refine ⟨max (max D₁ D₂) 8, le_max_of_le_right (by norm_num), ?_⟩
  intro A hpos hgcd hsum hen
  have mono : ∀ D : ℕ, D ≤ max (max D₁ D₂) 8 →
      A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m →
      A.card ^ (2 * m - 1) ≤ (max (max D₁ D₂) 8 * (A * A).card) ^ m :=
    fun D hD h => h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hD) m)
  let U := A ×ˢ A
  let P := fun p : ℕ × ℕ => (U.filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m ≤ A.card
  by_cases hlight : A.card ^ 2 ≤ 8 * (U.filter P).card
  · exact mono 8 (le_max_right _ _) (light_case A (by omega) hlight)
  · have split := card_filter_add_card_filter_not (s := U) P
    have hU : U.card = A.card ^ 2 := by simp [U, card_product, sq]
    have hneg : U.filter (fun p => ¬ P p) = U.filter (fun p =>
        A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m) := by
      refine filter_congr (fun p _ => ?_)
      simp only [P, U, not_le]
    have heavy : A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
        A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card := by
      rw [← hneg]
      omega
    rcases le_or_gt (A * A).card (A + A).card with hle | hlt
    · exact mono D₁ (le_max_of_le_left (le_max_left _ _))
        (k₁ A hpos hgcd hsum hen heavy hle)
    · exact mono D₂ (le_max_of_le_left (le_max_right _ _))
        (k₂ A hpos hgcd hsum hen heavy hlt)

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1
