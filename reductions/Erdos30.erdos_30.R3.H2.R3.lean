import OMAReductions.R_Erdos30_erdos_30_R3

/-!
# Balanced pairs of rulers and binary construction

Write F(n) for h(n²). A cut between the two middle marks of a Sidon ruler
gives two shorter rulers. Their positive differences are disjoint, or
equivalently the sums with one mark in each part are all distinct.
We prove this extraction below, allowing one unused mark for odd sizes.

The packing question concerns two separated rulers of equal size. It
requires no condition on coincidences between a mixed sum and a sum
from a single ruler. The construction question only asks to add a
power of two q to a smaller root length r. It only credits the old
ruler with up to r marks. Removing successive leading binary digits
makes the errors summable by a geometric series.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R3

open Filter

/-- Extract two separated k-mark rulers whose mixed sums are distinct. -/
def H1 : Prop :=
  ∀ N k : ℕ, 2 * k ≤ Erdos30.h N →
    ∃ B C : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ C ⊆ Finset.Icc 1 N ∧
      B.card = k ∧ C.card = k ∧ (∀ b ∈ B, ∀ c ∈ C, b < c) ∧
      IsSidon (B : Set ℕ) ∧ IsSidon (C : Set ℕ) ∧
      Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (↑(B ×ˢ C) : Set (ℕ × ℕ))

/-- Adding the leading binary digit costs at most a subpower of that digit. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ K : ℕ, ∀ j r : ℕ, K ≤ 2 ^ j → r < 2 ^ j →
    ((2 : ℝ) ^ j) + ↑(min r (Erdos30.h (r ^ 2))) ≤
      (Erdos30.h ((2 ^ j + r) ^ 2) : ℝ) + ((2 : ℝ) ^ j) ^ s

/-- Packing bound for a pair of Sidon rulers sharing no positive difference. -/
def H3 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∀ B C : Finset ℕ, B ⊆ Finset.Icc 1 ((2 * m) ^ 2) → C ⊆ Finset.Icc 1 ((2 * m) ^ 2) →
      B.card = C.card → (∀ b ∈ B, ∀ c ∈ C, b < c) →
      IsSidon (B : Set ℕ) → IsSidon (C : Set ℕ) →
      Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (↑(B ×ˢ C) : Set (ℕ × ℕ)) →
      (B.card : ℝ) ≤ m + (m : ℝ) ^ s

lemma prefix_card (A : Finset ℕ) (k : ℕ) (hk : k ≤ A.card) :
    ∃ t : ℕ, (A.filter (fun x ↦ x < t)).card = k := by
  have hex : ∃ t : ℕ, k ≤ (A.filter (fun x ↦ x < t)).card := by
    refine ⟨A.sup id + 1, ?_⟩
    have hall : ∀ x ∈ A, x < A.sup id + 1 := fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    rw [Finset.filter_true_of_mem hall]
    exact hk
  refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
  cases ht : Nat.find hex with
  | zero => simp
  | succ t =>
    have hlt : (A.filter (fun x ↦ x < t)).card < k :=
      Nat.lt_of_not_ge (Nat.find_min hex (by omega : t < Nat.find hex))
    have hsub : A.filter (fun x ↦ x < t + 1) ⊆ insert t (A.filter (fun x ↦ x < t)) := by
      intro x hx
      obtain ⟨hxA, hxlt⟩ := Finset.mem_filter.mp hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hxlt) with he | he
      · exact Finset.mem_insert.mpr (.inl he)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hxA, he⟩))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans hlt)

/-- The extraction is unconditional. The cut works also for an empty half. -/
theorem balanced_extraction : H1 := by
  intro N k hk
  unfold Erdos30.h Finset.maxSidonSubsetCard at hk
  let S := (Finset.Icc 1 N).powerset.filter fun A : Finset ℕ ↦ IsSidon (A : Set ℕ)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  have hsize : 2 * k ≤ A.card := hk.trans_eq hmax
  obtain ⟨hsub, hs⟩ := Finset.mem_filter.mp hA
  have hfit := Finset.mem_powerset.mp hsub
  obtain ⟨t, ht⟩ := prefix_card A k (by omega)
  let B := A.filter (fun x ↦ x < t)
  have hrest : k ≤ (A.filter fun x ↦ ¬ x < t).card := by
    have he := Finset.card_filter_add_card_filter_not (s := A) (fun x ↦ x < t)
    omega
  obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hrest
  have hbA : B ⊆ A := Finset.filter_subset _ _
  have hcA : C ⊆ A := hC.trans (Finset.filter_subset _ _)
  have hsep : ∀ b ∈ B, ∀ c ∈ C, b < c := by
    intro b hb c hc'
    exact lt_of_lt_of_le (Finset.mem_filter.mp hb).2
      (le_of_not_gt (Finset.mem_filter.mp (hC hc')).2)
  refine ⟨B, C, hbA.trans hfit, hcA.trans hfit, ht, hc, hsep,
    Set.IsSidon.subset hs (Finset.coe_subset.mpr hbA),
    Set.IsSidon.subset hs (Finset.coe_subset.mpr hcA), ?_⟩
  rintro ⟨b,c⟩ hbc ⟨d,e⟩ hde heq
  obtain ⟨hb, hc'⟩ := Finset.mem_product.mp hbc
  obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
  rcases hs b (hbA hb) d (hbA hd) c (hcA hc') e (hcA he) heq with h | h
  · exact Prod.ext h.1 h.2
  · exact ((hsep b hb e he).ne h.1).elim

/-- Each remainder is at most half the previous argument. The constant
term covers the entire tail once the leading digit falls below K. -/
lemma binary_lower (h : H2) {s : ℝ} (hs : 0 < s) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ n : ℕ,
      (n : ℝ) ≤ ↑(min n (Erdos30.h (n ^ 2))) + D + C * (n : ℝ) ^ s := by
  obtain ⟨K, hK⟩ := h s hs
  let a := (1 / 2 : ℝ) ^ s
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  let C := (1 - a)⁻¹
  have hC : 0 ≤ C := (inv_pos.mpr (sub_pos.mpr ha)).le
  have hCa : C * (1 - a) = 1 := inv_mul_cancel₀ (sub_pos.mpr ha).ne'
  refine ⟨2 * K, C, by positivity, hC, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpow := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    by_cases hn : n ≤ 2 * K
    · have hn' : (n : ℝ) ≤ 2 * K := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) (min n (Erdos30.h (n ^ 2)))]
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (by omega : 1 ≤ n) (by decide : 1 < (2 : ℕ))
    rw [pow_succ] at hj'
    let r := n - 2 ^ j
    have hnr : 2 ^ j + r = n := Nat.add_sub_of_le hj
    have hr : r < 2 ^ j := by omega
    have hprev := ih r (by omega)
    have hstep := hK j r (by omega) hr
    rw [hnr] at hstep
    have he : (2 : ℝ) ^ j + r = n := by exact_mod_cast hnr
    have hjle : ((2 : ℝ) ^ j) ^ s ≤ (n : ℝ) ^ s :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj) hs.le
    have hrle : (r : ℝ) ≤ 1 / 2 * (n : ℝ) := by
      have htw : 2 * (r : ℝ) ≤ n := by exact_mod_cast (show 2 * r ≤ n by omega)
      linarith
    have hgeo := Real.rpow_le_rpow (Nat.cast_nonneg r) hrle hs.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Nat.cast_nonneg n)] at hgeo
    have htail : C * (r : ℝ) ^ s + (n : ℝ) ^ s ≤ C * (n : ℝ) ^ s := by
      change (r : ℝ) ^ s ≤ a * (n : ℝ) ^ s at hgeo
      linarith only [mul_le_mul_of_nonneg_left hgeo hC,
        congrArg (fun x : ℝ ↦ x * (n : ℝ) ^ s) hCa]
    rcases le_total n (Erdos30.h (n ^ 2)) with hl | hl
    · rw [min_eq_left hl]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    · rw [min_eq_right hl]
      linarith only [hprev, hstep, he, hjle, htail]

lemma pair_upper (h₁ : H1) (h₃ : H3) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      (Erdos30.h ((2 * m) ^ 2) : ℝ) ≤ 2 * (m : ℝ) + 2 * (m : ℝ) ^ s + 1 := by
  obtain ⟨K, hK⟩ := h₃ s hs
  refine ⟨K, fun m hm ↦ ?_⟩
  let k := Erdos30.h ((2 * m) ^ 2) / 2
  obtain ⟨B, C, hb, hc, hbk, hck, hsep, hsb, hsc, hinj⟩ :=
    h₁ ((2 * m) ^ 2) k (by dsimp [k]; omega)
  have hu := hK m hm B C hb hc (hbk.trans hck.symm) hsep hsb hsc hinj
  have hround : Erdos30.h ((2 * m) ^ 2) ≤ 2 * B.card + 1 := by dsimp [k] at hbk; omega
  have hr : (Erdos30.h ((2 * m) ^ 2) : ℝ) ≤ 2 * (B.card : ℝ) + 1 := by
    exact_mod_cast hround
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R3.H2 := by
  intro h₁ h₂ h₃ δ hδ
  let s := δ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨D, C, hD, _, hl⟩ := binary_lower h₂ hs
  obtain ⟨K, hu⟩ := pair_upper h₁ h₃ hs
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (2 * D + 2 * C + 3))
  refine ⟨max (max L K) 1, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp : (1 : ℝ) ≤ (m : ℝ) ^ s := Real.one_le_rpow hm1 hs.le
  have hlarge : 2 * D + 2 * C + 3 ≤ (m : ℝ) ^ s := hL m (by omega)
  have hcoef := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (Nat.cast_nonneg m) s)
  rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg m) hs.le hs.le,
      show s + s = δ by dsimp [s]; ring] at hcoef
  have hmin := Nat.cast_le (α := ℝ) |>.mpr (min_le_right m (Erdos30.h (m ^ 2)))
  linarith only [hu m (by omega), hl m, hmin, hcoef,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * D + 1 by positivity)]

end OMA.R_Erdos30_erdos_30_R3_H2_R3
