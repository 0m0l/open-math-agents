import OMAStatements.S_mo_378752
import Mathlib

-- ===== LabA =====
open OMA.S_mo_378752

namespace LabA

theorem sur_nonempty_left {X Y : Finset ℝ} (h : Surrounds X Y) : X.Nonempty := by
  rcases h 1 0 (Or.inl one_ne_zero) with ⟨t, ht, _⟩ | ⟨t, _, h2⟩
  · exact ⟨t, ht⟩
  · exfalso
    linarith

theorem sur_nonempty_right {X Y : Finset ℝ} (h : Surrounds X Y) : Y.Nonempty := by
  rcases h (-1) 0 (Or.inl (by norm_num)) with ⟨t, _, h2⟩ | ⟨t, ht, _⟩
  · exfalso
    linarith
  · exact ⟨t, ht⟩

theorem sur_shape1 {l r y : ℝ} (hl : l < y) (hr : y < r) : Surrounds {l, r} {y} := by
  intro a b hab
  by_cases h : a + b * y < 0
  · right
    exact ⟨y, Finset.mem_singleton_self y, h⟩
  · left
    rw [not_lt] at h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨l, by simp, ?_⟩
      nlinarith [mul_pos (neg_pos.mpr hb) (sub_pos.mpr hl)]
    · have ha : a ≠ 0 := by
        rcases hab with h1 | h1
        · exact h1
        · exact absurd hb h1
      have ha0 : 0 ≤ a := by
        rw [hb] at h
        linarith
      have ha1 : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      refine ⟨l, by simp, ?_⟩
      rw [hb]
      linarith
    · refine ⟨r, by simp, ?_⟩
      nlinarith [mul_pos hb (sub_pos.mpr hr)]

theorem sur_shape2 {l r x : ℝ} (hl : l < x) (hr : x < r) : Surrounds {x} {l, r} := by
  intro a b hab
  by_cases h : 0 < a + b * x
  · left
    exact ⟨x, Finset.mem_singleton_self x, h⟩
  · right
    rw [not_lt] at h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨r, by simp, ?_⟩
      nlinarith [mul_pos (neg_pos.mpr hb) (sub_pos.mpr hr)]
    · have ha : a ≠ 0 := by
        rcases hab with h1 | h1
        · exact h1
        · exact absurd hb h1
      have ha0 : a ≤ 0 := by
        rw [hb] at h
        linarith
      have ha1 : a < 0 := lt_of_le_of_ne ha0 ha
      refine ⟨l, by simp, ?_⟩
      rw [hb]
      linarith
    · refine ⟨l, by simp, ?_⟩
      nlinarith [mul_pos hb (sub_pos.mpr hl)]

theorem sur_shape3 {l r : ℝ} (hlr : l < r) : Surrounds {l, r} {l, r} := by
  intro a b hab
  rcases lt_trichotomy b 0 with hb | hb | hb
  · by_cases h : 0 < a + b * l
    · left
      exact ⟨l, by simp, h⟩
    · right
      rw [not_lt] at h
      refine ⟨r, by simp, ?_⟩
      nlinarith [mul_pos (neg_pos.mpr hb) (sub_pos.mpr hlr)]
  · have ha : a ≠ 0 := by
      rcases hab with h1 | h1
      · exact h1
      · exact absurd hb h1
    rcases lt_or_gt_of_ne ha with h1 | h1
    · right
      refine ⟨l, by simp, ?_⟩
      rw [hb]
      linarith
    · left
      refine ⟨l, by simp, ?_⟩
      rw [hb]
      linarith
  · by_cases h : 0 < a + b * r
    · left
      exact ⟨r, by simp, h⟩
    · right
      rw [not_lt] at h
      refine ⟨l, by simp, ?_⟩
      nlinarith [mul_pos hb (sub_pos.mpr hlr)]

theorem pair_le_sum {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) {X : Finset ℝ} {u v : ℝ}
    (huv : u ≠ v) (hu : u ∈ X) (hv : v ∈ X) : w u + w v ≤ ∑ x ∈ X, w x := by
  have hsub : ({u, v} : Finset ℝ) ⊆ X := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h1 | h1
    · rw [h1]
      exact hu
    · rw [h1]
      exact hv
  have h2 : ∑ x ∈ ({u, v} : Finset ℝ), w x ≤ ∑ x ∈ X, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
  rw [Finset.sum_pair huv] at h2
  exact h2

theorem clause2 : ∀ (P M : Finset ℝ) (wp wm : ℝ → ℝ),
      (∀ x, 0 ≤ wp x) → (∀ x, 0 ≤ wm x) →
      ∀ (X Y : Finset ℝ), X ⊆ P → Y ⊆ M → Surrounds X Y →
        ∃ A B, Candidate P M wp wm A B ∧ Surrounds A B ∧
          rayCost wp wm A B ≤ rayCost wp wm X Y := by
  intro P M wp wm hwp hwm X Y hXP hYM hS
  have hXne : X.Nonempty := sur_nonempty_left hS
  have hYne : Y.Nonempty := sur_nonempty_right hS
  obtain ⟨xm, hxmX, hxm_le⟩ : ∃ xm ∈ X, ∀ t ∈ X, xm ≤ t :=
    ⟨X.min' hXne, X.min'_mem hXne, fun t ht => X.min'_le t ht⟩
  obtain ⟨xM, hxMX, hxM_ge⟩ : ∃ xM ∈ X, ∀ t ∈ X, t ≤ xM :=
    ⟨X.max' hXne, X.max'_mem hXne, fun t ht => X.le_max' t ht⟩
  obtain ⟨ym, hymY, hym_le⟩ : ∃ ym ∈ Y, ∀ t ∈ Y, ym ≤ t :=
    ⟨Y.min' hYne, Y.min'_mem hYne, fun t ht => Y.min'_le t ht⟩
  obtain ⟨yM, hyMY, hyM_ge⟩ : ∃ yM ∈ Y, ∀ t ∈ Y, t ≤ yM :=
    ⟨Y.max' hYne, Y.max'_mem hYne, fun t ht => Y.le_max' t ht⟩
  have h1 : ym < xM := by
    rcases hS (-xM) 1 (Or.inr one_ne_zero) with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · have := hxM_ge t ht
      linarith
    · have := hym_le t ht
      linarith
  have h2 : xm < yM := by
    rcases hS xm (-1) (Or.inr (by norm_num)) with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · have := hxm_le t ht
      linarith
    · have := hyM_ge t ht
      linarith
  by_cases hA : ∃ y ∈ Y, xm < y ∧ y < xM
  · obtain ⟨y, hyY, hy1, hy2⟩ := hA
    have hxmF : xm ∈ P.filter (fun x => x < y) := Finset.mem_filter.mpr ⟨hXP hxmX, hy1⟩
    have hxMF : xM ∈ P.filter (fun x => y < x) := Finset.mem_filter.mpr ⟨hXP hxMX, hy2⟩
    obtain ⟨l, hl, hlmin⟩ := Finset.exists_min_image (P.filter (fun x => x < y)) wp ⟨xm, hxmF⟩
    obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image (P.filter (fun x => y < x)) wp ⟨xM, hxMF⟩
    rw [Finset.mem_filter] at hl hr
    have hlr : l ≠ r := ne_of_lt (lt_trans hl.2 hr.2)
    refine ⟨{l, r}, {y}, Or.inl ⟨y, hYM hyY, l, r, ⟨hl.1, hr.1, hl.2, hr.2, ?_, ?_⟩, rfl, rfl⟩,
      sur_shape1 hl.2 hr.2, ?_⟩
    · intro x hx hxy
      exact hlmin x (Finset.mem_filter.mpr ⟨hx, hxy⟩)
    · intro x hx hxy
      exact hrmin x (Finset.mem_filter.mpr ⟨hx, hxy⟩)
    · have c1 : wp l ≤ wp xm := hlmin xm hxmF
      have c2 : wp r ≤ wp xM := hrmin xM hxMF
      have c3 : wp xm + wp xM ≤ ∑ x ∈ X, wp x :=
        pair_le_sum hwp (ne_of_lt (lt_trans hy1 hy2)) hxmX hxMX
      have c4 : wm y ≤ ∑ x ∈ Y, wm x := Finset.single_le_sum (fun i _ => hwm i) hyY
      unfold rayCost
      rw [Finset.sum_pair hlr, Finset.sum_singleton]
      linarith
  · by_cases hB : ∃ x ∈ X, ym < x ∧ x < yM
    · obtain ⟨x, hxX, hx1, hx2⟩ := hB
      have hymF : ym ∈ M.filter (fun t => t < x) := Finset.mem_filter.mpr ⟨hYM hymY, hx1⟩
      have hyMF : yM ∈ M.filter (fun t => x < t) := Finset.mem_filter.mpr ⟨hYM hyMY, hx2⟩
      obtain ⟨l, hl, hlmin⟩ := Finset.exists_min_image (M.filter (fun t => t < x)) wm ⟨ym, hymF⟩
      obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image (M.filter (fun t => x < t)) wm ⟨yM, hyMF⟩
      rw [Finset.mem_filter] at hl hr
      have hlr : l ≠ r := ne_of_lt (lt_trans hl.2 hr.2)
      refine ⟨{x}, {l, r},
        Or.inr (Or.inl ⟨x, hXP hxX, l, r, ⟨hl.1, hr.1, hl.2, hr.2, ?_, ?_⟩, rfl, rfl⟩),
        sur_shape2 hl.2 hr.2, ?_⟩
      · intro t ht htx
        exact hlmin t (Finset.mem_filter.mpr ⟨ht, htx⟩)
      · intro t ht htx
        exact hrmin t (Finset.mem_filter.mpr ⟨ht, htx⟩)
      · have c1 : wm l ≤ wm ym := hlmin ym hymF
        have c2 : wm r ≤ wm yM := hrmin yM hyMF
        have c3 : wm ym + wm yM ≤ ∑ t ∈ Y, wm t :=
          pair_le_sum hwm (ne_of_lt (lt_trans hx1 hx2)) hymY hyMY
        have c4 : wp x ≤ ∑ t ∈ X, wp t := Finset.single_le_sum (fun i _ => hwp i) hxX
        unfold rayCost
        rw [Finset.sum_pair hlr, Finset.sum_singleton]
        linarith
    · have hA' : ∀ y ∈ Y, xm < y → xM ≤ y :=
        fun y hy hxy => not_lt.mp (fun hyx => hA ⟨y, hy, hxy, hyx⟩)
      have hB' : ∀ x ∈ X, ym < x → yM ≤ x :=
        fun x hx hyx => not_lt.mp (fun hxy => hB ⟨x, hx, hyx, hxy⟩)
      have e1 : ym ≤ xm := by
        by_contra hc
        rw [not_le] at hc
        have := hA' ym hymY hc
        linarith
      have e2 : xM ≤ yM := hA' yM hyMY h2
      have e3 : xm ≤ ym := by
        by_contra hc
        rw [not_le] at hc
        have := hB' xm hxmX hc
        linarith
      have e4 : yM ≤ xM := hB' xM hxMX h1
      have el : xm = ym := le_antisymm e3 e1
      have er : xM = yM := le_antisymm e2 e4
      have hlt : xm < xM := by
        rw [el]
        exact h1
      have hxmY : xm ∈ Y := by
        rw [el]
        exact hymY
      have hxMY : xM ∈ Y := by
        rw [er]
        exact hyMY
      have hl0 : xm ∈ P ∩ M := Finset.mem_inter.mpr ⟨hXP hxmX, hYM hxmY⟩
      have hr0 : xM ∈ P ∩ M := Finset.mem_inter.mpr ⟨hXP hxMX, hYM hxMY⟩
      have h0F : (xm, xM) ∈ ((P ∩ M) ×ˢ (P ∩ M)).filter (fun p : ℝ × ℝ => p.1 < p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl0, hr0⟩, hlt⟩
      obtain ⟨⟨l, r⟩, hp, hpmin⟩ := Finset.exists_min_image
        (((P ∩ M) ×ˢ (P ∩ M)).filter (fun p : ℝ × ℝ => p.1 < p.2))
        (fun p : ℝ × ℝ => (wp p.1 + wm p.1) + (wp p.2 + wm p.2)) ⟨(xm, xM), h0F⟩
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hlS, hrS⟩, hlr⟩ := hp
      have hlr' : l < r := hlr
      refine ⟨{l, r}, {l, r}, Or.inr (Or.inr ⟨l, r, ⟨hlS, hrS, hlr', ?_⟩, rfl, rfl⟩),
        sur_shape3 hlr', ?_⟩
      · intro x hx z hz hxz
        exact hpmin (x, z) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hxz⟩)
      · have c0 : (wp l + wm l) + (wp r + wm r) ≤ (wp xm + wm xm) + (wp xM + wm xM) :=
          hpmin (xm, xM) h0F
        have c3 : wp xm + wp xM ≤ ∑ x ∈ X, wp x := pair_le_sum hwp (ne_of_lt hlt) hxmX hxMX
        have c4 : wm xm + wm xM ≤ ∑ x ∈ Y, wm x := pair_le_sum hwm (ne_of_lt hlt) hxmY hxMY
        unfold rayCost
        rw [Finset.sum_pair (ne_of_lt hlr'), Finset.sum_pair (ne_of_lt hlr')]
        linarith

theorem eval_eq {n : ℕ} (pt : Fin n → Point) (c j : Fin n) (h : (pt j).1 ≠ (pt c).1)
    (a b : ℝ) :
    evaluate pt c j a b = ((pt j).1 - (pt c).1) * (a + b * ordinate pt c j) := by
  have hd : (pt j).1 - (pt c).1 ≠ 0 := sub_ne_zero.mpr h
  have e : ((pt j).2 - (pt c).2) / ((pt j).1 - (pt c).1) * ((pt j).1 - (pt c).1)
      = (pt j).2 - (pt c).2 := by
    field_simp
  unfold evaluate ordinate
  linear_combination (-b) * e

theorem clause1 : ∀ (n : ℕ) (pt : Fin n → Point) (c : Fin n) (T : Finset (Fin n)),
      (∀ j ∈ T, (pt j).1 ≠ (pt c).1) →
      (SurroundsAt pt c T ↔ Surrounds (plusRays pt c T) (minusRays pt c T)) := by
  intro n pt c T hT
  constructor
  · intro h a b hab
    obtain ⟨j, hj, hpos⟩ := h a b hab
    rw [eval_eq pt c j (hT j hj)] at hpos
    rcases lt_or_gt_of_ne (hT j hj) with hlt | hgt
    · right
      refine ⟨ordinate pt c j,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, hlt⟩), ?_⟩
      have hneg : (pt j).1 - (pt c).1 < 0 := sub_neg.mpr hlt
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg (neg_nonneg.mpr hneg.le) hcon]
    · left
      refine ⟨ordinate pt c j,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, hgt⟩), ?_⟩
      have hp : 0 < (pt j).1 - (pt c).1 := sub_pos.mpr hgt
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg hp.le (neg_nonneg.mpr hcon)]
  · intro h a b hab
    rcases h a b hab with ⟨t, ht, hpos⟩ | ⟨t, ht, hneg⟩
    · unfold plusRays at ht
      rw [Finset.mem_image] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      rw [Finset.mem_filter] at hj
      refine ⟨j, hj.1, ?_⟩
      rw [eval_eq pt c j (hT j hj.1)]
      exact mul_pos (sub_pos.mpr hj.2) hpos
    · unfold minusRays at ht
      rw [Finset.mem_image] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      rw [Finset.mem_filter] at hj
      refine ⟨j, hj.1, ?_⟩
      rw [eval_eq pt c j (hT j hj.1)]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hj.2) hneg

end LabA

-- ===== LabB =====
namespace LabB
open OMA.S_mo_378752

noncomputable def pt : Fin 8 → Point :=
  ![(-1, 0), (0, 3), (0, -3), (-3, 0), (101, 0), (100, 3), (100, -3), (103, 0)]

def S : Fin 8 → Finset (Fin 8) :=
  ![{1, 2, 3}, ∅, ∅, ∅, {5, 6, 7}, ∅, ∅, ∅]

def cut : Fin 8 → Bool :=
  ![true, true, true, true, false, false, false, false]

theorem pt_inj : Function.Injective pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (exfalso; norm_num [pt, Prod.ext_iff] at h)

theorem not_surr (c : Fin 8) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ j, evaluate pt c j a b ≤ 0) : ∀ T, ¬SurroundsAt pt c T := by
  intro T hT
  obtain ⟨j, _, hj⟩ := hT a b hab
  linarith [h j]

theorem ns1 : ∀ T, ¬SurroundsAt pt 1 T :=
  not_surr 1 0 1 (Or.inr one_ne_zero)
    (by intro j; fin_cases j <;> simp [evaluate, pt])

theorem ns2 : ∀ T, ¬SurroundsAt pt 2 T :=
  not_surr 2 0 (-1) (Or.inr (by norm_num))
    (by intro j; fin_cases j <;> simp [evaluate, pt])

theorem ns3 : ∀ T, ¬SurroundsAt pt 3 T :=
  not_surr 3 (-1) 0 (Or.inl (by norm_num))
    (by intro j; fin_cases j <;> simp [evaluate, pt] <;> norm_num)

theorem ns5 : ∀ T, ¬SurroundsAt pt 5 T :=
  not_surr 5 0 1 (Or.inr one_ne_zero)
    (by intro j; fin_cases j <;> simp [evaluate, pt])

theorem ns6 : ∀ T, ¬SurroundsAt pt 6 T :=
  not_surr 6 0 (-1) (Or.inr (by norm_num))
    (by intro j; fin_cases j <;> simp [evaluate, pt])

theorem ns7 : ∀ T, ¬SurroundsAt pt 7 T :=
  not_surr 7 1 0 (Or.inl one_ne_zero)
    (by intro j; fin_cases j <;> simp [evaluate, pt] <;> norm_num)

theorem len_le (c j : Fin 8) (B : ℝ) (hB : 0 ≤ B)
    (h : ((pt j).1 - (pt c).1) ^ 2 + ((pt j).2 - (pt c).2) ^ 2 ≤ B ^ 2) :
    length pt c j ≤ B :=
  Real.sqrt_le_iff.mpr ⟨hB, h⟩

theorem len_ge (c j : Fin 8) (B : ℝ)
    (h : B ^ 2 ≤ ((pt j).1 - (pt c).1) ^ 2 + ((pt j).2 - (pt c).2) ^ 2) :
    B ≤ length pt c j :=
  Real.le_sqrt_of_sq_le h

theorem small_mem0 : ∀ j : Fin 8, j ≠ 0 → j ∉ ({4, 5, 6, 7} : Finset (Fin 8)) →
    j ∈ ({1, 2, 3} : Finset (Fin 8)) := by decide

theorem small_mem4 : ∀ j : Fin 8, j ≠ 4 → j ∉ ({0, 1, 2, 3} : Finset (Fin 8)) →
    j ∈ ({5, 6, 7} : Finset (Fin 8)) := by decide

/-! hub 0 -/

theorem sur0 : SurroundsAt pt 0 {1, 2, 3} := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  have e1 := hcon 1 (by decide)
  have e2 := hcon 2 (by decide)
  have e3 := hcon 3 (by decide)
  simp [evaluate, pt] at e1 e2 e3
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  rcases hab with h | h
  · exact h ha
  · exact h hb

theorem cost0 : cost pt 0 {1, 2, 3} ≤ 12 := by
  have h := Finset.sum_le_card_nsmul ({1, 2, 3} : Finset (Fin 8)) (fun j => length pt 0 j) 4
    (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        (apply len_le _ _ _ (by norm_num); simp [pt]; norm_num))
  have hc : ({1, 2, 3} : Finset (Fin 8)).card = 3 := by decide
  rw [hc] at h
  calc cost pt 0 {1, 2, 3} ≤ 3 • (4 : ℝ) := h
    _ = 12 := by norm_num

theorem far0 : ∀ j ∈ ({4, 5, 6, 7} : Finset (Fin 8)), 101 ≤ length pt 0 j := by
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl <;>
    (apply len_ge; simp [pt]; norm_num)

theorem need0 (T : Finset (Fin 8)) (hT : SurroundsAt pt 0 T)
    (hsub : ∀ j ∈ T, j ∈ ({1, 2, 3} : Finset (Fin 8))) :
    (1 : Fin 8) ∈ T ∧ (2 : Fin 8) ∈ T ∧ (3 : Fin 8) ∈ T := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hkT, hk⟩ := hT 0 1 (Or.inr one_ne_zero)
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exact hkT
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exfalso; simp [evaluate, pt] at hk
  · obtain ⟨k, hkT, hk⟩ := hT 0 (-1) (Or.inr (by norm_num))
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exact hkT
    · exfalso; simp [evaluate, pt] at hk
  · obtain ⟨k, hkT, hk⟩ := hT (-1) 0 (Or.inl (by norm_num))
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exact hkT

theorem hub0 : UniqueOptimum pt 0 {1, 2, 3} := by
  refine ⟨by decide, sur0, ?_⟩
  intro T h0 hT
  by_cases hfar : ∃ j ∈ T, j ∈ ({4, 5, 6, 7} : Finset (Fin 8))
  · right
    obtain ⟨j, hjT, hj⟩ := hfar
    have h1 := far0 j hj
    have h2 : length pt 0 j ≤ cost pt 0 T :=
      Finset.single_le_sum (f := fun i => length pt 0 i)
        (fun i _ => Real.sqrt_nonneg _) hjT
    have h3 := cost0
    linarith
  · left
    push Not at hfar
    have hsub : ∀ j ∈ T, j ∈ ({1, 2, 3} : Finset (Fin 8)) := fun j hj =>
      small_mem0 j (fun h => h0 (h ▸ hj)) (hfar j hj)
    obtain ⟨m1, m2, m3⟩ := need0 T hT hsub
    apply Finset.Subset.antisymm
    · exact hsub
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact m1
      · exact m2
      · exact m3

/-! hub 4 -/

theorem sur4 : SurroundsAt pt 4 {5, 6, 7} := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  have e1 := hcon 5 (by decide)
  have e2 := hcon 6 (by decide)
  have e3 := hcon 7 (by decide)
  simp [evaluate, pt] at e1 e2 e3
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  rcases hab with h | h
  · exact h ha
  · exact h hb

theorem cost4 : cost pt 4 {5, 6, 7} ≤ 12 := by
  have h := Finset.sum_le_card_nsmul ({5, 6, 7} : Finset (Fin 8)) (fun j => length pt 4 j) 4
    (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        (apply len_le _ _ _ (by norm_num); simp [pt]; norm_num))
  have hc : ({5, 6, 7} : Finset (Fin 8)).card = 3 := by decide
  rw [hc] at h
  calc cost pt 4 {5, 6, 7} ≤ 3 • (4 : ℝ) := h
    _ = 12 := by norm_num

theorem far4 : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 8)), 101 ≤ length pt 4 j := by
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl <;>
    (apply len_ge; simp [pt] <;> norm_num)

theorem need4 (T : Finset (Fin 8)) (hT : SurroundsAt pt 4 T)
    (hsub : ∀ j ∈ T, j ∈ ({5, 6, 7} : Finset (Fin 8))) :
    (5 : Fin 8) ∈ T ∧ (6 : Fin 8) ∈ T ∧ (7 : Fin 8) ∈ T := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hkT, hk⟩ := hT 0 1 (Or.inr one_ne_zero)
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exact hkT
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exfalso; simp [evaluate, pt] at hk
  · obtain ⟨k, hkT, hk⟩ := hT 0 (-1) (Or.inr (by norm_num))
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exact hkT
    · exfalso; simp [evaluate, pt] at hk
  · obtain ⟨k, hkT, hk⟩ := hT 1 0 (Or.inl one_ne_zero)
    have hk3 := hsub k hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk3
    rcases hk3 with rfl | rfl | rfl
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exfalso; simp [evaluate, pt] at hk; linarith
    · exact hkT

theorem hub4 : UniqueOptimum pt 4 {5, 6, 7} := by
  refine ⟨by decide, sur4, ?_⟩
  intro T h0 hT
  by_cases hfar : ∃ j ∈ T, j ∈ ({0, 1, 2, 3} : Finset (Fin 8))
  · right
    obtain ⟨j, hjT, hj⟩ := hfar
    have h1 := far4 j hj
    have h2 : length pt 4 j ≤ cost pt 4 T :=
      Finset.single_le_sum (f := fun i => length pt 4 i)
        (fun i _ => Real.sqrt_nonneg _) hjT
    have h3 := cost4
    linarith
  · left
    push Not at hfar
    have hsub : ∀ j ∈ T, j ∈ ({5, 6, 7} : Finset (Fin 8)) := fun j hj =>
      small_mem4 j (fun h => h0 (h ▸ hj)) (hfar j hj)
    obtain ⟨m1, m2, m3⟩ := need4 T hT hsub
    apply Finset.Subset.antisymm
    · exact hsub
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact m1
      · exact m2
      · exact m3

theorem all_c : ∀ c : Fin 8,
    UniqueOptimum pt c (S c) ∨ (S c = ∅ ∧ ∀ T, ¬SurroundsAt pt c T) := by
  intro c
  fin_cases c
  · exact Or.inl hub0
  · exact Or.inr ⟨rfl, ns1⟩
  · exact Or.inr ⟨rfl, ns2⟩
  · exact Or.inr ⟨rfl, ns3⟩
  · exact Or.inl hub4
  · exact Or.inr ⟨rfl, ns5⟩
  · exact Or.inr ⟨rfl, ns6⟩
  · exact Or.inr ⟨rfl, ns7⟩

theorem cut_ok : ∀ c j : Fin 8, j ∈ S c → cut c = cut j := by decide

theorem clause3 :
    (∃ (pt : Fin 8 → Point) (S : Fin 8 → Finset (Fin 8)) (cut : Fin 8 → Bool),
      Function.Injective pt ∧
      (∀ c, UniqueOptimum pt c (S c) ∨ (S c = ∅ ∧ ∀ T, ¬SurroundsAt pt c T)) ∧
      (∀ c j, j ∈ S c → cut c = cut j) ∧
      (∃ c j, j ∈ S c ∧ cut c = true) ∧ (∃ c j, j ∈ S c ∧ cut c = false)) :=
  ⟨pt, S, cut, pt_inj, all_c, cut_ok,
    ⟨0, 1, by decide, rfl⟩, ⟨4, 5, by decide, rfl⟩⟩

end LabB

theorem OMA.solution : type_of% @OMA.S_mo_378752.main :=
  ⟨LabA.clause1, LabA.clause2, LabB.clause3⟩
