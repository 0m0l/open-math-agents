import OMAReductions.R_Erdos52_erdos_52_R3_H2_R1

/-!
# A dense set of pairs with four simultaneous multiplicity bounds

Order each pair, then distinguish comparable entries from pairs separated
by a factor of two. One region contains at least a quarter of the square.
Inside it maximize the number of pairs less a charge for each distinct
coordinate, sum and product. Removing an entire fiber saves at least the
charge for its label, so every surviving fiber is large *inside the same
set of pairs*. Even removing several fibers must pay for all labels lost.

If the two original images are small the charges leave at least an eighth
of the square. The two remaining estimates concern only sets supporting
such configurations. They use the original images in the conclusion,
so neither needs a stronger sum-product bound for restricted images.
-/

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R3_H2_R1_H1_R2

private lemma select_pairs (U : Finset (ℤ × ℤ)) (f : Fin 4 → ℤ × ℤ → ℤ)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ E ⊆ U, (U.card : ℝ) - ∑ i, w i * ((U.image (f i)).card : ℝ) ≤ E.card ∧
      (∀ F ⊆ E, ∑ i, w i * (((E.image (f i)).card : ℝ) - (F.image (f i)).card) ≤
        (E.card : ℝ) - F.card) ∧
      ∀ p ∈ E, ∀ i, w i ≤ ((E.filter (fun q => f i q = f i p)).card : ℝ) := by
  let score (B : Finset (ℤ × ℤ)) : ℝ := (B.card : ℝ) - ∑ i, w i * ((B.image (f i)).card : ℝ)
  obtain ⟨E, hE, opt⟩ := U.powerset.exists_max_image score
    ⟨U, mem_powerset.mpr Subset.rfl⟩
  have sub := mem_powerset.mp hE
  have budget (F : Finset (ℤ × ℤ)) (hF : F ⊆ E) :
      ∑ i, w i * (((E.image (f i)).card : ℝ) - (F.image (f i)).card) ≤
        (E.card : ℝ) - F.card := by
    have h := opt F (mem_powerset.mpr (hF.trans sub))
    simp only [mul_sub, sum_sub_distrib]
    unfold score at h
    linarith
  refine ⟨E, sub, (opt U (mem_powerset.mpr Subset.rfl)).trans
    (sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity))), budget, ?_⟩
  intro p hp i
  let F := E.filter (fun q => ¬ f i q = f i p)
  have hF : F ⊆ E := filter_subset _ _
  have drop : (F.image (f i)).card < (E.image (f i)).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (image_subset_image hF)).mpr
      ⟨f i p, mem_image_of_mem _ hp, ?_⟩
    intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    exact (mem_filter.mp hq).2 he
  have split : ((E.filter (fun q => f i q = f i p)).card : ℝ) + F.card = E.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := E) (fun q => f i q = f i p)
  calc
    w i ≤ w i * (((E.image (f i)).card : ℝ) - (F.image (f i)).card) := by
      apply le_mul_of_one_le_right (hw i)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast drop
    _ ≤ ∑ j, w j * (((E.image (f j)).card : ℝ) - (F.image (f j)).card) := by
      apply single_le_sum _ (mem_univ i)
      intro j _
      exact mul_nonneg (hw j) (sub_nonneg.mpr (by
        exact_mod_cast card_le_card (image_subset_image (f := f j) hF)))
    _ ≤ (E.card : ℝ) - F.card := budget F hF
    _ = _ := by linarith

private lemma region (A : Finset ℤ) :
    ∃ U ⊆ A ×ˢ A, (A.card : ℝ)^2 ≤ 4 * U.card ∧
      ((∀ p ∈ U, p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1) ∨ (∀ p ∈ U, 2 * p.1 < p.2)) := by
  let T := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have cover : A ×ˢ A ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases le_total x y with hxy | hyx
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hxy⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(y,x), mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩, hyx⟩, rfl⟩)
  have ht : A.card * A.card ≤ T.card + T.card := by
    rw [← card_product]
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  let P := fun p : ℤ × ℤ => p.2 ≤ 2 * p.1
  have hc := card_filter_add_card_filter_not (s := T) P
  have sub : T ⊆ A ×ˢ A := filter_subset _ _
  rw [sq]
  by_cases h : A.card * A.card ≤ 4 * (T.filter P).card
  · refine ⟨T.filter P, (filter_subset _ _).trans sub, by exact_mod_cast h, Or.inl ?_⟩
    intro p hp
    exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  · refine ⟨T.filter (fun p => ¬ P p), (filter_subset _ _).trans sub, ?_, Or.inr ?_⟩
    · exact_mod_cast (show A.card * A.card ≤ 4 * (T.filter (fun p => ¬ P p)).card by omega)
    · intro p hp
      exact lt_of_not_ge (mem_filter.mp hp).2

/-- Comparable entries. The charges for the two coordinates are linear in
the size of the set, and the charges for sums and products are its ε-th power. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
    (∀ a ∈ A, 0 < a) →
    let n := (A.card : ℝ)
    let f : Fin 4 → ℤ × ℤ → ℤ := ![Prod.fst, Prod.snd, fun p => p.1 + p.2, fun p => p.1 * p.2]
    let w : Fin 4 → ℝ := ![n / 32, n / 32, n ^ ε, n ^ ε]
    ∀ E ⊆ A ×ˢ A, n ^ 2 ≤ 8 * E.card →
      (∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1) →
      (∀ F ⊆ E, ∑ i, w i * (((E.image (f i)).card : ℝ) - (F.image (f i)).card) ≤
        (E.card : ℝ) - F.card) →
      (∀ p ∈ E, ∀ i, w i ≤ ((E.filter (fun q => f i q = f i p)).card : ℝ)) →
      C * n ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ)

/-- Separated entries. The charges for the two coordinates are linear in
the size of the set, and the charges for sums and products are its ε-th power. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
    (∀ a ∈ A, 0 < a) →
    let n := (A.card : ℝ)
    let f : Fin 4 → ℤ × ℤ → ℤ := ![Prod.fst, Prod.snd, fun p => p.1 + p.2, fun p => p.1 * p.2]
    let w : Fin 4 → ℝ := ![n / 32, n / 32, n ^ ε, n ^ ε]
    ∀ E ⊆ A ×ˢ A, n ^ 2 ≤ 8 * E.card →
      (∀ p ∈ E, 2 * p.1 < p.2) →
      (∀ F ⊆ E, ∑ i, w i * (((E.image (f i)).card : ℝ) - (F.image (f i)).card) ≤
        (E.card : ℝ) - F.card) →
      (∀ p ∈ E, ∀ i, w i ≤ ((E.filter (fun q => f i q = f i p)).card : ℝ)) →
      C * n ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H2_R1.H1 := by
  intro hnear hfar ε hε hε'
  obtain ⟨c, hc, near⟩ := hnear ε hε hε'
  obtain ⟨d, hd, far⟩ := hfar ε hε hε'
  refine ⟨min (1/32) (min c d), by positivity, ?_⟩
  intro A hA
  let n := (A.card : ℝ)
  let M := (max (A + A).card (A * A).card : ℝ)
  change min (1/32) (min c d) * n ^ (2 - ε) ≤ M
  have nonneg : 0 ≤ n := by unfold n; positivity
  have lift_bound {b : ℝ} (hb : min (1/32) (min c d) ≤ b) (h : b * n ^ (2 - ε) ≤ M) :
      min (1/32) (min c d) * n ^ (2 - ε) ≤ M :=
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg nonneg _)).trans h
  by_cases big : 1/32 * n ^ (2 - ε) ≤ M
  · exact lift_bound (min_le_left _ _) big
  have hn : 0 < n := by
    rcases nonneg.eq_or_lt with he | hl
    · exfalso
      apply big
      rw [← he, Real.zero_rpow (by linarith : (2 : ℝ) - ε ≠ 0), mul_zero]
      unfold M
      positivity
    · exact hl
  have small : n ^ ε * M ≤ n ^ 2 / 32 := by
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge big) (Real.rpow_nonneg nonneg ε)
    calc
      _ ≤ _ := h
      _ = (n ^ ε * n ^ (2 - ε)) / 32 := by ring
      _ = _ := by rw [← Real.rpow_add hn, add_sub_cancel, Real.rpow_two]
  obtain ⟨U, hU, large, side⟩ := region A
  change n^2 ≤ 4 * U.card at large
  let f : Fin 4 → ℤ × ℤ → ℤ := ![Prod.fst, Prod.snd, fun p => p.1 + p.2, fun p => p.1 * p.2]
  let w : Fin 4 → ℝ := ![n / 32, n / 32, n ^ ε, n ^ ε]
  have hw (i : Fin 4) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> positivity
  obtain ⟨E, hE, score, budget, fibers⟩ := select_pairs U f w hw
  have coords (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      w i * ((U.image (f i)).card : ℝ) ≤ n / 32 * n := by
    have h : U.image (f i) ⊆ A := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp (hU hp)
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
    have he : w i = n / 32 := by rcases hi with rfl | rfl <;> rfl
    rw [he]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) (by positivity)
  have sums : U.image (f 2) ⊆ A + A := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp (hU hp)
    exact mem_add.mpr ⟨_,ha,_,hb,rfl⟩
  have prods : U.image (f 3) ⊆ A * A := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp (hU hp)
    exact mem_mul.mpr ⟨_,ha,_,hb,rfl⟩
  have h₂ : w 2 * ((U.image (f 2)).card : ℝ) ≤ n ^ 2 / 32 :=
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card sums) :
      ((U.image (f 2)).card : ℝ) ≤ (A + A).card).trans (le_max_left _ ((A * A).card : ℝ)))
      (Real.rpow_nonneg nonneg ε)).trans small
  have h₃ : w 3 * ((U.image (f 3)).card : ℝ) ≤ n ^ 2 / 32 :=
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card prods) :
      ((U.image (f 3)).card : ℝ) ≤ (A * A).card).trans (le_max_right ((A + A).card : ℝ) _))
      (Real.rpow_nonneg nonneg ε)).trans small
  have dense : n ^ 2 ≤ 8 * E.card := by
    rw [Fin.sum_univ_four] at score
    linarith only [score, large, coords 0 (Or.inl rfl), coords 1 (Or.inr rfl), h₂, h₃]
  rcases side with h | h
  · exact lift_bound ((min_le_right _ _).trans (min_le_left _ _))
      (near A hA E (hE.trans hU) dense (fun p hp => h p (hE hp)) budget fibers)
  · exact lift_bound ((min_le_right _ _).trans (min_le_right _ _))
      (far A hA E (hE.trans hU) dense (fun p hp => h p (hE hp)) budget fibers)

end OMA.R_Erdos52_erdos_52_R3_H2_R1_H1_R2
