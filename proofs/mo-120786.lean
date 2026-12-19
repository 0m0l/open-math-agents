import OMAStatements.S_mo_120786

open OMA.S_mo_120786
open HahnSeries

namespace OMA.P_mo_120786

private noncomputable def monomial (t : ℝ) : Series := HahnSeries.single t 1

private lemma top_monomial (t : ℝ) : (monomial t).orderTop = (t : WithTop ℝ) :=
  orderTop_single one_ne_zero

private lemma finite_order {x : Series} {u : ℝ} :
    x.orderTop = (u : WithTop ℝ) ↔ x ≠ 0 ∧ x.order = u := by
  by_cases h : x = 0
  · simp [h]
  · simp [h, ← order_eq_orderTop_of_ne_zero h]

private lemma top_add_of_lt {x y : Series} {u v : ℝ}
    (hx : x.orderTop = (u : WithTop ℝ)) (hy : y.orderTop = (v : WithTop ℝ)) (h : u < v) :
    (x + y).orderTop = (u : WithTop ℝ) := by
  rw [orderTop_add_eq_left, hx]
  simpa [hx, hy] using h

private lemma top_sub_of_lt {x y : Series} {u v : ℝ}
    (hx : x.orderTop = (u : WithTop ℝ)) (hy : y.orderTop = (v : WithTop ℝ)) (h : u < v) :
    (x - y).orderTop = (u : WithTop ℝ) := by
  rw [sub_eq_add_neg]
  exact top_add_of_lt hx (by simpa using hy) h

private lemma top_sub_of_gt {x y : Series} {u v : ℝ}
    (hx : x.orderTop = (u : WithTop ℝ)) (hy : y.orderTop = (v : WithTop ℝ)) (h : v < u) :
    (x - y).orderTop = (v : WithTop ℝ) := by
  calc
    (x - y).orderTop = (-(y - x)).orderTop := by rw [neg_sub]
    _ = (y - x).orderTop := orderTop_neg
    _ = (v : WithTop ℝ) := top_sub_of_lt hy hx h

private lemma top_add_lower {x y : Series} {u v w : ℝ}
    (hx : x.orderTop = (u : WithTop ℝ)) (hy : y.orderTop = (v : WithTop ℝ))
    (hz : (x + y).orderTop = (w : WithTop ℝ)) :
    min u v ≤ w := by
  have H := min_orderTop_le_orderTop_add (x := x) (y := y)
  rw [hx, hy, hz, ← WithTop.coe_min] at H
  exact WithTop.coe_le_coe.mp H

private lemma top_one : (1 : Series).orderTop = ((0 : ℝ) : WithTop ℝ) :=
  orderTop_one

private lemma forward {t : ℝ} (ht : 0 ≤ t) {x y : Series} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (1 + x) * y = monomial t - x) : (x.order, y.order) ∈ localSmoothing t := by
  change (x.order ≤ 0 ∧ y.order = 0) ∨
    (x.order = 0 ∧ y.order ≤ 0) ∨
    (0 ≤ x.order ∧ x.order ≤ t ∧ y.order = x.order) ∨
    (t ≤ x.order ∧ y.order = t) ∨ (x.order = t ∧ t ≤ y.order)
  have hxt : x.orderTop = (x.order : WithTop ℝ) := finite_order.mpr ⟨hx, rfl⟩
  have hdt := fun (u : ℝ) (ho : (1 + x).orderTop = (u : WithTop ℝ)) =>
    finite_order.mp ho
  have hnt := fun (u : ℝ) (ho : (monomial t - x).orderTop = (u : WithTop ℝ)) =>
    finite_order.mp ho
  have he := congrArg HahnSeries.order h
  rcases lt_trichotomy x.order 0 with hu | hu | hu
  · have hd := hdt _ (by rw [add_comm]; exact top_add_of_lt hxt top_one hu)
    have hn := hnt _ (top_sub_of_gt (top_monomial t) hxt (lt_of_lt_of_le hu ht))
    rw [HahnSeries.order_mul hd.1 hy, hd.2, hn.2] at he
    exact Or.inl ⟨hu.le, by linarith⟩
  · by_cases ht0 : t = 0
    · rcases le_total y.order 0 with hv | hv
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu.trans ht0.symm, ht0 ▸ hv⟩)))
    · have hn := hnt _ (top_sub_of_gt (top_monomial t) hxt (by rw [hu]; exact lt_of_le_of_ne ht (Ne.symm ht0)))
      have hd : 1 + x ≠ 0 := by intro h0; apply hn.1; rw [← h, h0, zero_mul]
      have hl := top_add_lower top_one hxt (finite_order.mpr ⟨hd, rfl⟩)
      rw [HahnSeries.order_mul hd hy, hn.2] at he
      rw [hu, min_self] at hl
      exact Or.inr (Or.inl ⟨hu, by linarith⟩)
  · have hd := hdt _ (top_add_of_lt top_one hxt hu)
    rw [HahnSeries.order_mul hd.1 hy, hd.2, zero_add] at he
    rcases lt_trichotomy x.order t with hut | hut | hut
    · have hn := hnt _ (top_sub_of_gt (top_monomial t) hxt hut)
      exact Or.inr (Or.inr (Or.inl ⟨hu.le, hut.le, he.trans hn.2⟩))
    · have hn : monomial t - x ≠ 0 := by
        rw [← h]; exact mul_ne_zero hd.1 hy
      have hneg : (-x).orderTop = (x.order : WithTop ℝ) := by simpa using hxt
      have hl : min t x.order ≤ (monomial t - x).order := by
        apply top_add_lower (top_monomial t) hneg
        simpa only [sub_eq_add_neg] using (finite_order.mpr ⟨hn, rfl⟩)
      rw [hut, min_self, ← he] at hl
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hut, hl⟩)))
    · have hn := hnt _ (top_sub_of_lt (top_monomial t) hxt hut)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hut.le, he.trans hn.2⟩)))

private lemma lift {t u v d : ℝ} {x : Series} (hx : x.orderTop = (u : WithTop ℝ))
    (hd : (1 + x).orderTop = (d : WithTop ℝ))
    (hn : (monomial t - x).orderTop = ((d + v : ℝ) : WithTop ℝ)) :
    (u, v) ∈ tropicalization (-monomial t) := by
  obtain ⟨hxn, hxo⟩ := finite_order.mp hx
  obtain ⟨hdn, hdo⟩ := finite_order.mp hd
  obtain ⟨hnn, hno⟩ := finite_order.mp hn
  let y := (monomial t - x) / (1 + x)
  have hyn : y ≠ 0 := div_ne_zero hnn hdn
  have hy : (1 + x) * y = monomial t - x := by
    dsimp [y]
    rw [mul_comm, div_mul_cancel₀ _ hdn]
  have hyo := congrArg HahnSeries.order hy
  rw [HahnSeries.order_mul hdn hyn, hdo, hno] at hyo
  refine ⟨x, y, hxn, hyn, ?_, Prod.ext hxo (by dsimp; linarith)⟩
  linear_combination hy

private lemma top_two : (HahnSeries.single (0 : ℝ) (2 : ℂ)).orderTop =
    ((0 : ℝ) : WithTop ℝ) := orderTop_single (by norm_num)

private lemma one_add_single_one (s : ℝ) :
    monomial s + monomial s = HahnSeries.single s (2 : ℂ) := by
  unfold monomial
  rw [← HahnSeries.single_add]
  norm_num

private lemma midpoint {t : ℝ} (ht : 0 ≤ t) :
    ((0 : ℝ), (0 : ℝ)) ∈ tropicalization (-monomial t) := by
  let x : Series := HahnSeries.single 0 2
  apply lift (x := x) (d := 0) top_two
  · change (1 + HahnSeries.single 0 (2 : ℂ) : Series).orderTop =
      ((0 : ℝ) : WithTop ℝ)
    rw [← HahnSeries.single_zero_one, ← HahnSeries.single_add]
    exact orderTop_single (by norm_num)
  · rw [zero_add]
    rcases ht.eq_or_lt with ht | ht
    · subst t
      change (monomial 0 - HahnSeries.single 0 (2 : ℂ)).orderTop =
        ((0 : ℝ) : WithTop ℝ)
      unfold monomial
      rw [← HahnSeries.single_sub]
      exact orderTop_single (by norm_num)
    · exact top_sub_of_gt (top_monomial t) top_two ht

private lemma lift_first {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ 0) :
    (u, (0 : ℝ)) ∈ tropicalization (-monomial t) := by
  rcases hu.eq_or_lt with rfl | hu
  · exact midpoint ht
  apply lift (d := u) (top_monomial u)
  · rw [add_comm]
    exact top_add_of_lt (top_monomial u) top_one hu
  · rw [add_zero]
    exact top_sub_of_gt (top_monomial t) (top_monomial u) (lt_of_lt_of_le hu ht)

private lemma lift_diagonal {t u : ℝ} (hu : 0 < u) (hut : u < t) :
    (u, u) ∈ tropicalization (-monomial t) := by
  apply lift (d := 0) (top_monomial u)
  · exact top_add_of_lt top_one (top_monomial u) hu
  · rw [zero_add]
    exact top_sub_of_gt (top_monomial t) (top_monomial u) hut

private lemma lift_last {t v : ℝ} (ht : 0 ≤ t) (hv : t ≤ v) :
    (t, v) ∈ tropicalization (-monomial t) := by
  rcases hv.eq_or_lt with rfl | hv
  · rcases ht.eq_or_lt with ht | ht
    · subst t
      exact midpoint le_rfl
    · have hx : (-monomial t).orderTop = (t : WithTop ℝ) := by
        simpa using top_monomial t
      apply lift (d := 0) hx
      · exact top_add_of_lt top_one hx ht
      · rw [zero_add, sub_neg_eq_add, one_add_single_one]
        exact orderTop_single (by norm_num)
  · let x := monomial t - monomial v
    have hx : x.orderTop = (t : WithTop ℝ) :=
      top_sub_of_lt (top_monomial t) (top_monomial v) hv
    apply lift (d := 0) hx
    · rcases ht.eq_or_lt with ht | ht
      · subst t
        have h : 1 + x = HahnSeries.single (0 : ℝ) (2 : ℂ) - monomial v := by
          dsimp [x]
          have he : monomial 0 = (1 : Series) := HahnSeries.single_zero_one
          rw [← one_add_single_one, he]
          ring
        rw [h]
        exact top_sub_of_lt top_two (top_monomial v) hv
      · exact top_add_of_lt top_one hx ht
    · have h : monomial t - x = monomial v := by dsimp [x]; ring
      rw [h, zero_add]
      exact top_monomial v

private lemma swap {c : Series} {u v : ℝ} (h : (u, v) ∈ tropicalization c) :
    (v, u) ∈ tropicalization c := by
  obtain ⟨x, y, hx, hy, he, hp⟩ := h
  refine ⟨y, x, hy, hx, ?_, congrArg Prod.swap hp⟩
  simpa [mul_comm, add_right_comm] using he

lemma tropicalization_neg_monomial {t : ℝ} (ht : 0 ≤ t) :
    tropicalization (-monomial t) = localSmoothing t := by
  ext ⟨u,v⟩
  constructor
  · rintro ⟨x, y, hx, hy, h, hp⟩
    rw [← hp]
    apply forward ht hx hy
    linear_combination h
  · intro h
    change (u ≤ 0 ∧ v = 0) ∨ (u = 0 ∧ v ≤ 0) ∨
      (0 ≤ u ∧ u ≤ t ∧ v = u) ∨ (t ≤ u ∧ v = t) ∨ (u = t ∧ t ≤ v) at h
    rcases h with ⟨hu, rfl⟩ | ⟨rfl, hv⟩ | ⟨hu, hut, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
    · exact lift_first ht hu
    · exact swap (lift_first ht hv)
    · rcases hu.eq_or_lt with hu | hu
      · rw [← hu]
        exact midpoint ht
      · rcases hut.eq_or_lt with rfl | hut
        · exact lift_last ht le_rfl
        · exact lift_diagonal hu hut
    · exact swap (lift_last ht hu)
    · exact lift_last ht hv

end OMA.P_mo_120786

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120786.main) := by
  intro h
  have hn := h (fun _ => (-1 : ℂ)) (fun _ _ => by norm_num)
    (fun s _ => by
      apply Continuous.continuousWithinAt
      unfold complexCoeff
      fun_prop)
    (fun t ht => by
      rw [HahnSeries.single_neg]
      exact OMA.P_mo_120786.tropicalization_neg_monomial ht)
  obtain ⟨x, y, _, _, hf, hy, hx⟩ := hn
  have hye : y = -1 := by linear_combination hy
  have hxe : x = -1 := by linear_combination hx
  rw [hxe, hye] at hf
  norm_num at hf
