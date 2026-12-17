import OMAReductions.R_wp_crossing_number_R1
import Mathlib

section PureBool

def sortedSign (b0 b1 b2 b3 : Bool) (i j k : Fin 4) : Int :=
  if i = 1 ∧ j = 2 ∧ k = 3 then (if b0 then 1 else -1)
  else if i = 0 ∧ j = 2 ∧ k = 3 then (if b1 then -1 else 1)
  else if i = 0 ∧ j = 1 ∧ k = 3 then (if b2 then 1 else -1)
  else if i = 0 ∧ j = 1 ∧ k = 2 then (if b3 then -1 else 1)
  else 0

def sideSign4 (b0 b1 b2 b3 : Bool) (i j k : Fin 4) : Int :=
  if i = j ∨ i = k ∨ j = k then 0
  else if i < j ∧ j < k then sortedSign b0 b1 b2 b3 i j k
  else if i < k ∧ k < j then -sortedSign b0 b1 b2 b3 i k j
  else if j < i ∧ i < k then -sortedSign b0 b1 b2 b3 j i k
  else if j < k ∧ k < i then sortedSign b0 b1 b2 b3 j k i
  else if k < i ∧ i < j then sortedSign b0 b1 b2 b3 k i j
  else -sortedSign b0 b1 b2 b3 k j i

def oppCountBool (b0 b1 b2 b3 : Bool) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (Finset.univ.filter (fun k : Fin 4 => sideSign4 b0 b1 b2 b3 i j k = 1)).card *
    (Finset.univ.filter (fun k : Fin 4 => sideSign4 b0 b1 b2 b3 i j k = -1)).card

def inHullSignBool (b0 b1 b2 b3 : Bool) (q a b c : Fin 4) : Bool :=
  (decide (sideSign4 b0 b1 b2 b3 a b c = 1) && decide (sideSign4 b0 b1 b2 b3 q b c = 1) &&
    decide (sideSign4 b0 b1 b2 b3 a q c = 1) && decide (sideSign4 b0 b1 b2 b3 a b q = 1)) ||
  (decide (sideSign4 b0 b1 b2 b3 a b c = -1) && decide (sideSign4 b0 b1 b2 b3 q b c = -1) &&
    decide (sideSign4 b0 b1 b2 b3 a q c = -1) && decide (sideSign4 b0 b1 b2 b3 a b q = -1))

def convex4SignBool (b0 b1 b2 b3 : Bool) : Bool :=
  !inHullSignBool b0 b1 b2 b3 0 1 2 3 &&
  !inHullSignBool b0 b1 b2 b3 1 0 2 3 &&
  !inHullSignBool b0 b1 b2 b3 2 0 1 3 &&
  !inHullSignBool b0 b1 b2 b3 3 0 1 2

lemma bool_four_identity (b0 b1 b2 b3 : Bool)
    (h_not_all_true : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true))
    (h_not_all_false : ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false)) :
    (cond (convex4SignBool b0 b1 b2 b3) 2 0) + oppCountBool b0 b1 b2 b3 = 6 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h_not_all_false
  all_goals try decide
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h_not_all_true

end PureBool

section Helpers
open OMA.S_wp_crossing_number
open scoped Classical

lemma side_self_left (p r : P) : side p p r = 0 := by unfold side; ring
lemma side_self_mid (p q : P) : side p q p = 0 := by unfold side; ring
lemma side_self_right (p q : P) : side p q q = 0 := by unfold side; ring
lemma side_swap12 (a b c : P) : side b a c = -side a b c := by unfold side; ring
lemma side_swap23 (a b c : P) : side a c b = -side a b c := by unfold side; ring
lemma side_swap13 (a b c : P) : side c b a = -side a b c := by unfold side; ring
lemma side_rot (a b c : P) : side b c a = side a b c := by unfold side; ring

lemma collinear_of_side_eq_zero {a b c : P} (hab : a ≠ b) (h : side a b c = 0) :
    Collinear ℝ ({a, b, c} : Set P) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | hxc
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · subst hxc
    unfold side at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i <;> simp <;> linarith
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp [vadd_eq_add]; field_simp; linarith
      · simp [vadd_eq_add]; field_simp; ring
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp [vadd_eq_add]; field_simp; ring
      · simp [vadd_eq_add]; field_simp; linarith

lemma side_ne_zero_of_genPos {A : Finset P} (hA : GeneralPosition A)
    {a b c : P} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : side a b c ≠ 0 := by
  intro h0
  have hsub : ({a, b, c} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  exact hA {a, b, c} hsub hcard (by simpa using collinear_of_side_eq_zero hab h0)

lemma cramer_sum (q a b c : P) :
    side q b c + side a q c + side a b q = side a b c := by
  unfold side; ring

lemma cramer_coord0 (q a b c : P) :
    side q b c * a 0 + side a q c * b 0 + side a b q * c 0 = side a b c * q 0 := by
  unfold side; ring

lemma cramer_coord1 (q a b c : P) :
    side q b c * a 1 + side a q c * b 1 + side a b q * c 1 = side a b c * q 1 := by
  unfold side; ring

lemma mem_convexHull_three_iff {q a b c : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : side a b c ≠ 0)
    (ha : side q b c ≠ 0) (hb : side a q c ≠ 0) (hc : side a b q ≠ 0) :
    q ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      (0 < side a b c ∧ 0 < side q b c ∧ 0 < side a q c ∧ 0 < side a b q) ∨
      (side a b c < 0 ∧ side q b c < 0 ∧ side a q c < 0 ∧ side a b q < 0) := by
  have hset : ({a, b, c} : Set P) = ↑({a, b, c} : Finset P) := by simp
  rw [hset, Finset.convexHull_eq]
  change (∃ w : P → ℝ, (∀ y ∈ ({a, b, c} : Finset P), 0 ≤ w y) ∧
    ∑ y ∈ ({a, b, c} : Finset P), w y = 1 ∧ ({a, b, c} : Finset P).centerMass w id = q) ↔ _
  constructor
  · rintro ⟨w, hw_nonneg, hw_sum, hw_cm⟩
    have hsum3 : ∑ y ∈ ({a, b, c} : Finset P), w y = w a + w b + w c := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [hbc]
      · simp [hab, hac]
    have hcm3 : ({a, b, c} : Finset P).centerMass w id = w a • a + w b • b + w c • c := by
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [hbc]
      · simp [hab, hac]
    rw [hsum3] at hw_sum
    rw [hcm3] at hw_cm
    have hq0 : q 0 = w a * a 0 + w b * b 0 + w c * c 0 := by rw [← hw_cm]; simp
    have hq1 : q 1 = w a * a 1 + w b * b 1 + w c * c 1 := by rw [← hw_cm]; simp
    have hwc_sub : w c = 1 - w a - w b := by linarith
    have hwa_sub : w a = 1 - w b - w c := by linarith
    have hwa_eq : side q b c = w a * side a b c := by unfold side; rw [hq0, hq1, hwc_sub]; ring
    have hwb_eq : side a q c = w b * side a b c := by unfold side; rw [hq0, hq1, hwc_sub]; ring
    have hwc_eq : side a b q = w c * side a b c := by unfold side; rw [hq0, hq1, hwa_sub]; ring
    have hwa_pos : 0 < w a := lt_of_le_of_ne (hw_nonneg a (by simp))
      (by intro H; apply ha; rw [hwa_eq, ← H, zero_mul])
    have hwb_pos : 0 < w b := lt_of_le_of_ne (hw_nonneg b (by simp))
      (by intro H; apply hb; rw [hwb_eq, ← H, zero_mul])
    have hwc_pos : 0 < w c := lt_of_le_of_ne (hw_nonneg c (by simp))
      (by intro H; apply hc; rw [hwc_eq, ← H, zero_mul])
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · right
      exact ⟨hneg, by rw [hwa_eq]; exact mul_neg_of_pos_of_neg hwa_pos hneg,
        by rw [hwb_eq]; exact mul_neg_of_pos_of_neg hwb_pos hneg,
        by rw [hwc_eq]; exact mul_neg_of_pos_of_neg hwc_pos hneg⟩
    · left
      exact ⟨hpos, by rw [hwa_eq]; exact mul_pos hwa_pos hpos,
        by rw [hwb_eq]; exact mul_pos hwb_pos hpos,
        by rw [hwc_eq]; exact mul_pos hwc_pos hpos⟩
  · intro hsigns
    let w : P → ℝ := fun y =>
      if y = a then side q b c / side a b c
      else if y = b then side a q c / side a b c
      else side a b q / side a b c
    have hwa : w a = side q b c / side a b c := by simp [w]
    have hwb : w b = side a q c / side a b c := by simp [w, hab.symm]
    have hwc : w c = side a b q / side a b c := by simp [w, hac.symm, hbc.symm]
    have hw_nonneg : ∀ y ∈ ({a, b, c} : Finset P), 0 ≤ w y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hwa]; rcases hsigns with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · exact le_of_lt (div_pos h2 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h2 h1)
      · rw [hwb]; rcases hsigns with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact le_of_lt (div_pos h3 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h3 h1)
      · rw [hwc]; rcases hsigns with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
        · exact le_of_lt (div_pos h4 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h4 h1)
    have hw_sum : ∑ y ∈ ({a, b, c} : Finset P), w y = 1 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, hwa, hwb, hwc]
      have hcs := cramer_sum q a b c
      field_simp
      linarith
    refine ⟨w, hw_nonneg, hw_sum, ?_⟩
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hwa, hwb, hwc]
    ext i
    fin_cases i
    · simp
      have hc0 := cramer_coord0 q a b c
      field_simp
      linarith
    · simp
      have hc1 := cramer_coord1 q a b c
      field_simp
      linarith

lemma pos_iff_sign {x : ℝ} (hx : x ≠ 0) :
    (0 < x ↔ (if decide (0 < x) then (1 : Int) else -1) = 1) ∧
    (x < 0 ↔ (if decide (0 < x) then (1 : Int) else -1) = -1) := by
  constructor
  · by_cases h : 0 < x <;> simp [h]
  · by_cases h : 0 < x
    · simp [h]; linarith
    · simp [h]; exact lt_of_le_of_ne (le_of_not_gt h) hx

lemma neg_pos_iff_sign {x : ℝ} (hx : x ≠ 0) :
    (0 < -x ↔ (if decide (0 < x) then (-1 : Int) else 1) = 1) ∧
    (-x < 0 ↔ (if decide (0 < x) then (-1 : Int) else 1) = -1) := by
  constructor
  · by_cases h : 0 < x
    · simp [h]; linarith
    · simp [h]; have := lt_of_le_of_ne (le_of_not_gt h) hx; linarith
  · by_cases h : 0 < x <;> simp [h]

lemma neg_sign_bridge {x : ℝ} {s : Int}
    (h : (0 < x ↔ s = 1) ∧ (x < 0 ↔ s = -1)) :
    (0 < -x ↔ -s = 1) ∧ (-x < 0 ↔ -s = -1) := by
  constructor
  · rw [neg_pos, h.2]; omega
  · rw [neg_lt_zero, h.1]; omega

lemma four_point_identity {T : Finset P} (hT4 : T.card = 4) (hTgp : GeneralPosition T) :
    (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
      (∑ x ∈ T, ∑ y ∈ T,
        (T.filter (fun r => 0 < side x y r)).card *
          (T.filter (fun r => side x y r < 0)).card) = 6 := by
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hT4).symm
  let p : Fin 4 → P := fun i => (e i).1
  have hp_mem : ∀ i, p i ∈ T := fun i => (e i).2
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hT_eq : T = Finset.univ.image p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    exact ⟨fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩
  have hp_side_ne : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → side (p i) (p j) (p k) ≠ 0 :=
    fun hij hik hjk => side_ne_zero_of_genPos hTgp (hp_mem _) (hp_mem _) (hp_mem _)
      (hp_inj.ne hij) (hp_inj.ne hik) (hp_inj.ne hjk)
  let l0 : ℝ := side (p 1) (p 2) (p 3)
  let l1 : ℝ := -side (p 0) (p 2) (p 3)
  let l2 : ℝ := side (p 0) (p 1) (p 3)
  let l3 : ℝ := -side (p 0) (p 1) (p 2)
  have hl0 : l0 ≠ 0 := hp_side_ne (by decide) (by decide) (by decide)
  have hl1 : l1 ≠ 0 := neg_ne_zero.mpr (hp_side_ne (by decide) (by decide) (by decide))
  have hl2 : l2 ≠ 0 := hp_side_ne (by decide) (by decide) (by decide)
  have hl3 : l3 ≠ 0 := neg_ne_zero.mpr (hp_side_ne (by decide) (by decide) (by decide))
  have hl_sum : l0 + l1 + l2 + l3 = 0 := by simp only [l0, l1, l2, l3, side]; ring
  let b0 : Bool := decide (0 < l0)
  let b1 : Bool := decide (0 < l1)
  let b2 : Bool := decide (0 < l2)
  let b3 : Bool := decide (0 < l3)
  have h_not_all_true : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) := by
    rintro ⟨h0, h1, h2, h3⟩
    simp only [b0, b1, b2, b3, decide_eq_true_eq] at h0 h1 h2 h3
    linarith
  have h_not_all_false : ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) := by
    rintro ⟨h0, h1, h2, h3⟩
    simp only [b0, b1, b2, b3, decide_eq_false_iff_not, not_lt] at h0 h1 h2 h3
    have := lt_of_le_of_ne h0 hl0
    have := lt_of_le_of_ne h1 hl1
    have := lt_of_le_of_ne h2 hl2
    have := lt_of_le_of_ne h3 hl3
    linarith
  have h_sorted : ∀ {i j k : Fin 4}, i < j ∧ j < k →
      (0 < side (p i) (p j) (p k) ↔ sortedSign b0 b1 b2 b3 i j k = 1) ∧
      (side (p i) (p j) (p k) < 0 ↔ sortedSign b0 b1 b2 b3 i j k = -1) := by
    intro i j k hijk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      dsimp only at hijk ⊢
      try (exfalso; revert hijk; decide)
    · change (0 < side (p 0) (p 1) (p 2) ↔ sortedSign b0 b1 b2 b3 0 1 2 = 1) ∧
        (side (p 0) (p 1) (p 2) < 0 ↔ sortedSign b0 b1 b2 b3 0 1 2 = -1)
      have heq : side (p 0) (p 1) (p 2) = -l3 := by simp [l3]
      rw [heq]; simpa [sortedSign, b3] using neg_pos_iff_sign hl3
    · simpa [sortedSign, b2, l2] using pos_iff_sign hl2
    · change (0 < side (p 0) (p 2) (p 3) ↔ sortedSign b0 b1 b2 b3 0 2 3 = 1) ∧
        (side (p 0) (p 2) (p 3) < 0 ↔ sortedSign b0 b1 b2 b3 0 2 3 = -1)
      have heq : side (p 0) (p 2) (p 3) = -l1 := by simp [l1]
      rw [heq]; simpa [sortedSign, b1] using neg_pos_iff_sign hl1
    · simpa [sortedSign, b0, l0] using pos_iff_sign hl0
  have h_sign : ∀ i j k : Fin 4,
      (0 < side (p i) (p j) (p k) ↔ sideSign4 b0 b1 b2 b3 i j k = 1) ∧
      (side (p i) (p j) (p k) < 0 ↔ sideSign4 b0 b1 b2 b3 i j k = -1) := by
    intro i j k
    unfold sideSign4
    split_ifs with hdup h1 h2 h3 h4 h5
    · rcases hdup with rfl | rfl | rfl
      · simp [side_self_left]
      · simp [side_self_mid]
      · simp [side_self_right]
    · exact h_sorted h1
    · rw [side_swap23]; exact neg_sign_bridge (h_sorted h2)
    · rw [side_swap12]; exact neg_sign_bridge (h_sorted h3)
    · rw [← side_rot]; exact h_sorted h4
    · rw [side_rot]; exact h_sorted h5
    · have h6 : k < j ∧ j < i := by omega
      rw [side_swap13]; exact neg_sign_bridge (h_sorted h6)
  have h_opp : (∑ x ∈ T, ∑ y ∈ T,
      (T.filter (fun r => 0 < side x y r)).card *
        (T.filter (fun r => side x y r < 0)).card) = oppCountBool b0 b1 b2 b3 := by
    rw [hT_eq]
    simp only [Finset.sum_image (fun _ _ _ _ h => hp_inj h)]
    unfold oppCountBool
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ hp_inj]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h_sign i j k).1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ hp_inj]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h_sign i j k).2
  have h_inHull : ∀ {q a b c : Fin 4},
      q ≠ a → q ≠ b → q ≠ c → a ≠ b → a ≠ c → b ≠ c →
      (p q ∈ convexHull ℝ ({p a, p b, p c} : Set P) ↔
        inHullSignBool b0 b1 b2 b3 q a b c = true) := by
    intro q a b c hqa hqb hqc hab hac hbc
    rw [mem_convexHull_three_iff (hp_inj.ne hab) (hp_inj.ne hac) (hp_inj.ne hbc)
      (hp_side_ne hab hac hbc) (hp_side_ne hqb hqc hbc)
      (hp_side_ne hqa.symm hac hqc) (hp_side_ne hab hqa.symm hqb.symm)]
    unfold inHullSignBool
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
      (h_sign a b c).1, (h_sign a b c).2,
      (h_sign q b c).1, (h_sign q b c).2,
      (h_sign a q c).1, (h_sign a q c).2,
      (h_sign a b q).1, (h_sign a b q).2]
  have h_erase : ∀ m : Fin 4,
      ((T.erase (p m) : Finset P) : Set P) = ↑((Finset.univ.erase m).image p) := by
    intro m
    rw [hT_eq]
    congr 1
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hne, i, rfl⟩
      exact ⟨i, fun him => hne (him ▸ rfl), rfl⟩
    · rintro ⟨i, him, rfl⟩
      exact ⟨hp_inj.ne him, i, rfl⟩
  have h_conv_iff : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔
      convex4SignBool b0 b1 b2 b3 = true := by
    have hforall : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔
        (∀ m : Fin 4, p m ∉ convexHull ℝ ((T.erase (p m) : Finset P) : Set P)) := by
      rw [hT_eq]
      simp
    rw [hforall, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have he3 : (Finset.univ.erase ((2 : Fin 3).succ)) = {0, 1, 2} := by decide
    have hs0 : ((T.erase (p 0) : Finset P) : Set P) = {p 1, p 2, p 3} := by
      rw [h_erase 0, he0]; simp
    have hs1 : ((T.erase (p 1) : Finset P) : Set P) = {p 0, p 2, p 3} := by
      rw [h_erase 1, he1]; simp
    have hs2 : ((T.erase (p 2) : Finset P) : Set P) = {p 0, p 1, p 3} := by
      rw [h_erase 2, he2]; simp
    have hs3 : ((T.erase (p ((2 : Fin 3).succ)) : Finset P) : Set P) = {p 0, p 1, p 2} := by
      rw [h_erase ((2 : Fin 3).succ), he3]; simp
    have hp3 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    rw [hs0, hs1, hs2, hs3, hp3]
    rw [h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold convex4SignBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true, and_assoc]
  have h_ite : (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) =
      cond (convex4SignBool b0 b1 b2 b3) 2 0 := by
    cases hbool : convex4SignBool b0 b1 b2 b3
    · rw [if_neg]; · rfl
      rw [h_conv_iff, hbool]; decide
    · rw [if_pos]; · rfl
      rw [h_conv_iff, hbool]
  rw [h_ite, h_opp]
  exact bool_four_identity b0 b1 b2 b3 h_not_all_true h_not_all_false

noncomputable def oppQuads (S : Finset P) : Finset (P × P × P × P) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter (fun t => 0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0)

lemma sum_opp_eq_card_quads (S : Finset P) :
    (∑ p ∈ S, ∑ q ∈ S,
      (S.filter (fun r => 0 < side p q r)).card *
        (S.filter (fun r => side p q r < 0)).card) = (oppQuads S).card := by
  have hmap : Set.MapsTo (fun t : P × P × P × P => (t.1, t.2.1))
      (oppQuads S : Set (P × P × P × P)) (((S ×ˢ S : Finset (P × P)) : Set (P × P))) := by
    intro t ht
    simp only [Finset.mem_coe, oppQuads, Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨ht.1.1, ht.1.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, ← Finset.sum_product']
  refine Finset.sum_congr rfl ?_
  rintro ⟨p, q⟩ hpq
  simp only [Finset.mem_product] at hpq
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun t _ => t.2.2) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product, Prod.mk.injEq] at ht ⊢
    rcases ht with ⟨⟨⟨_, _, hr, hs⟩, hpos, hneg⟩, rfl, rfl⟩
    exact ⟨⟨hr, hpos⟩, ⟨hs, hneg⟩⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter, Prod.mk.injEq] at ht1 ht2
    ext <;> simp [ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2, heq]
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter] at hrs
    refine ⟨(p, q, r, s), ?_, rfl⟩
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product]
    exact ⟨⟨⟨hpq.1, hpq.2, hrs.1.1, hrs.2.1⟩, hrs.1.2, hrs.2.2⟩, trivial⟩

lemma card_quad_set_eq_four {p q r s : P}
    (hpos : 0 < side p q r) (hneg : side p q s < 0) :
    ({p, q, r, s} : Finset P).card = 4 := by
  have hpq : p ≠ q := by rintro rfl; rw [side_self_left] at hpos; linarith
  have hpr : p ≠ r := by rintro rfl; rw [side_self_mid] at hpos; linarith
  have hqr : q ≠ r := by rintro rfl; rw [side_self_right] at hpos; linarith
  have hps : p ≠ s := by rintro rfl; rw [side_self_mid] at hneg; linarith
  have hqs : q ≠ s := by rintro rfl; rw [side_self_right] at hneg; linarith
  have hrs : r ≠ s := by rintro rfl; linarith
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hrs]
  · simp [hqr, hqs]
  · simp [hpq, hpr, hps]

lemma crossing_identity : OMA.R_wp_crossing_number_R1.H1 := by
  intro A hA
  rw [sum_opp_eq_card_quads A]
  let quadSet : P × P × P × P → Finset P := fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}
  have hmap : Set.MapsTo quadSet
      (oppQuads A : Set (P × P × P × P)) (A.powersetCard 4 : Set (Finset P)) := by
    intro t ht
    simp only [Finset.mem_coe, oppQuads, Finset.mem_filter, Finset.mem_product] at ht
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, card_quad_set_eq_four ht.2.1 ht.2.2⟩
    intro x hx
    simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2.1
    · exact ht.1.2.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber : ∀ T ∈ A.powersetCard 4,
      ((oppQuads A).filter (fun t => quadSet t = T)).card =
        ∑ x ∈ T, ∑ y ∈ T,
          (T.filter (fun r => 0 < side x y r)).card *
            (T.filter (fun r => side x y r < 0)).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [sum_opp_eq_card_quads T]
    congr 1
    ext ⟨p, q, r, s⟩
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product, quadSet]
    constructor
    · rintro ⟨⟨_, hpos, hneg⟩, rfl⟩
      exact ⟨⟨by simp, by simp, by simp, by simp⟩, hpos, hneg⟩
    · rintro ⟨⟨hp, hq, hr, hs⟩, hpos, hneg⟩
      have hsub : ({p, q, r, s} : Finset P) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have heqT : ({p, q, r, s} : Finset P) = T :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hT.2, card_quad_set_eq_four hpos hneg])
      exact ⟨⟨⟨hT.1 hp, hT.1 hq, hT.1 hr, hT.1 hs⟩, hpos, hneg⟩, heqT⟩
  rw [Finset.sum_congr rfl hfiber]
  have hrect : 2 * rectCross A =
      ∑ T ∈ A.powersetCard 4,
        if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0 := by
    unfold rectCross
    have hcf : (((A.powersetCard 4).filter (fun T : Finset P =>
        ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P))).card) =
      ∑ T ∈ A.powersetCard 4,
        if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [hrect, ← Finset.sum_add_distrib]
  have hterm : ∀ T ∈ A.powersetCard 4,
      (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
        (∑ x ∈ T, ∑ y ∈ T,
          (T.filter (fun r => 0 < side x y r)).card *
            (T.filter (fun r => side x y r < 0)).card) = 6 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact four_point_identity hT.2 (fun S hST => hA S (hST.trans hT.1))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

end Helpers

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H1 :=
  crossing_identity
