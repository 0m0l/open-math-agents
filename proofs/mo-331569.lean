import OMAStatements.S_mo_331569
import Mathlib

open OMA.S_mo_331569

namespace OMA.Mo331569Aux

private def slope (a b : ℚ) : ℚ := -a / b

private def height (c b : ℚ) : ℚ := c / b

private def side (b : ℚ) (s : Bool) : Bool := if 0 < b then s else !s

private def graph (V : ℚ × ℚ → Prop) (m t : ℚ) (s : Bool) : Prop :=
  (∃ p, V p ∧ p.2 = m * p.1 + t) ∧
  ∀ p, V p → if s then p.2 ≤ m * p.1 + t else m * p.1 + t ≤ p.2

private theorem factor (a b c : ℚ) (hb : b ≠ 0) (p : ℚ × ℚ) :
    eval2 a b c p = b * (p.2 - (slope a b * p.1 + height c b)) := by
  unfold eval2 slope height
  field_simp
  ring

private theorem zero_graph (a b c : ℚ) (hb : b ≠ 0) (p : ℚ × ℚ) :
    eval2 a b c p = 0 ↔ p.2 = slope a b * p.1 + height c b := by
  rw [factor a b c hb, mul_eq_zero_iff_left hb, sub_eq_zero]

private theorem tangent_graph {V : ℚ × ℚ → Prop} {a b c : ℚ} {s : Bool}
    (hb : b ≠ 0) (h : IsTangent2 V a b c s) :
    graph V (slope a b) (height c b) (side b s) := by
  obtain ⟨_, ⟨p, hp, hz⟩, hs⟩ := h
  refine ⟨⟨p, hp, (zero_graph a b c hb p).1 hz⟩, ?_⟩
  intro q hq
  have H := hs q hq
  rw [factor a b c hb] at H
  rcases lt_or_gt_of_ne hb with hn | hp
  · have hn' : ¬ 0 < b := not_lt_of_ge hn.le
    cases s <;> simp [side, hn'] at H ⊢
    · by_contra! hbad
      have hh := mul_pos_of_neg_of_neg hn (sub_neg.mpr hbad)
      linarith
    · by_contra! hbad
      have hh := mul_neg_of_neg_of_pos hn (sub_pos.mpr hbad)
      linarith
  · cases s <;> simp [side, hp] at H ⊢
    · by_contra! hbad
      have hh := mul_neg_of_pos_of_neg hp (sub_neg.mpr hbad)
      linarith
    · by_contra! hbad
      have hh := mul_pos hp (sub_pos.mpr hbad)
      linarith

private theorem graph_compare {V : ℚ × ℚ → Prop} {m t m' t' : ℚ} {s : Bool}
    (g : graph V m t s) (g' : graph V m' t' s) :
    ∃ p, V p ∧ m * p.1 + t ≤ m' * p.1 + t' := by
  obtain ⟨⟨p, hp, ep⟩, h⟩ := g
  obtain ⟨⟨q, hq, eq⟩, h'⟩ := g'
  cases s
  · exact ⟨q, hq, eq ▸ h q hq⟩
  · exact ⟨p, hp, ep ▸ h' p hp⟩

private theorem slope_le {m t m' t' x y : ℚ} (hxy : x < y)
    (hx : m * x + t ≤ m' * x + t') (hy : m' * y + t' ≤ m * y + t) :
    m' ≤ m := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

private theorem graph_unique {U V : ℚ × ℚ → Prop} {m t m' t' : ℚ} {s r : Bool}
    (sep : ∀ p, U p → ∀ q, V q → p.1 < q.1)
    (gu : graph U m t s) (gu' : graph U m' t' s)
    (gv : graph V m t r) (gv' : graph V m' t' r) :
    m = m' ∧ t = t' := by
  obtain ⟨p, hp, ep⟩ := graph_compare gu gu'
  obtain ⟨p', hp', ep'⟩ := graph_compare gu' gu
  obtain ⟨q, hq, eq⟩ := graph_compare gv gv'
  obtain ⟨q', hq', eq'⟩ := graph_compare gv' gv
  have hm := le_antisymm (slope_le (sep p' hp' q hq) ep' eq)
    (slope_le (sep p hp q' hq') ep eq')
  subst m'
  exact ⟨rfl, by linarith⟩

private theorem origin_graph (m : ℚ) (s : Bool) :
    graph (fun p : ℚ × ℚ => p = (0, 0)) m 0 s := by
  constructor
  · exact ⟨(0, 0), rfl, by simp⟩
  · rintro p rfl
    cases s <;> simp

private def quad (i k : ℕ) : ℚ := ((k : ℚ) - i) * ((k : ℚ) - (i + 1))

private theorem quad_nonneg (i k : ℕ) : 0 ≤ quad i k := by
  unfold quad
  by_cases h : k ≤ i
  · have hq : (k : ℚ) ≤ i := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (i + 1 : ℕ) ≤ k := by omega
    have hq : (i : ℚ) + 1 ≤ k := by exact_mod_cast h'
    exact mul_nonneg (by linarith) (by linarith)

private theorem quad_zero (i k : ℕ) : quad i k = 0 ↔ k = i ∨ k = i + 1 := by
  unfold quad
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast

private theorem eval_v3 (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (v3 k) =
      quad i k := by
  simp [eval3, plane3, v3, quad]
  ring

private theorem eval_w3 (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (w3 k) =
      quad i k := by
  simp [eval3, plane3, w3, quad]
  ring

private def weight (i : ℕ) : ℚ := ((i : ℚ) + 1) * ((i : ℚ) + 2)

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private theorem eval_v4 (i j k : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
      (hyper4 i j).2.1.2 (hyper4 i j).2.2 (v4 k) = weight j * quad i k := by
  simp [eval4, hyper4, v4, quad, weight]
  ring

private theorem eval_w4 (i j k : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
      (hyper4 i j).2.1.2 (hyper4 i j).2.2 (w4 k) = weight i * quad j k := by
  simp [eval4, hyper4, w4, quad, weight]
  ring

private theorem pick {n : ℕ} (i j : Fin (n - 1)) (h : i ≠ j) :
    ∃ k : Fin n, quad i.val k.val = 0 ∧ quad j.val k.val ≠ 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val ≠ j.val := fun he => h (Fin.ext he)
  by_cases hlt : i.val < j.val
  · refine ⟨⟨i.val, by omega⟩, (quad_zero _ _).2 (Or.inl rfl), ?_⟩
    change quad j.val i.val ≠ 0
    rw [Ne, quad_zero]
    omega
  · refine ⟨⟨i.val + 1, by omega⟩, (quad_zero _ _).2 (Or.inr rfl), ?_⟩
    change quad j.val (i.val + 1) ≠ 0
    rw [Ne, quad_zero]
    omega

private theorem adjacent {a b : ℚ} {i : ℕ}
    (ha : a = (i : ℚ) + 1) (hb : b = ((i + 1 : ℕ) : ℚ) + 1) : a ≠ b := by
  push_cast at hb
  linarith

private theorem dot_sub {d : ℕ} (u v w : Fin d → ℚ) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    simp only [dot]
    rw [ih]
    ring

private theorem vertical_impossible {U V : ℚ × ℚ → Prop} {a b c : ℚ} {s r : Bool}
    (hu : ∀ p, U p → p.1 < 0) (hv : ∀ p, V p → 0 < p.1)
    (h : IsBitangent2 U V a b c s r) : b ≠ 0 := by
  rintro rfl
  obtain ⟨⟨hn, ⟨p, hp, ep⟩, _⟩, ⟨_, ⟨q, hq, eq⟩, _⟩⟩ := h
  have ha : a ≠ 0 := hn.resolve_right (by simp)
  have he : a * (p.1 - q.1) = 0 := by
    simp [eval2] at ep eq
    linear_combination ep - eq
  exact (sub_ne_zero.mpr ((hu p hp).trans (hv q hq)).ne)
    ((mul_eq_zero_iff_left ha).1 he)

end OMA.Mo331569Aux

open OMA.Mo331569Aux

theorem OMA.solution : type_of% @OMA.S_mo_331569.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U V hu hv L S h
    let C : Fin 5 → Bool × Bool := fun i =>
      (side (L i).2.1 (S i).1, side (L i).2.1 (S i).2)
    obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt C (by decide)
    have h₁ := vertical_impossible hu hv (h i)
    have h₂ := vertical_impossible hu hv (h j)
    have hs := congrArg Prod.fst hc
    have hr := congrArg Prod.snd hc
    change side (L i).2.1 (S i).1 = side (L j).2.1 (S j).1 at hs
    change side (L i).2.1 (S i).2 = side (L j).2.1 (S j).2 at hr
    obtain ⟨hm, ht⟩ := graph_unique (fun p hp q hq => (hu p hp).trans (hv q hq))
      (tangent_graph h₁ (h i).1) (hs ▸ tangent_graph h₂ (h j).1)
      (tangent_graph h₁ (h i).2) (hr ▸ tangent_graph h₂ (h j).2)
    refine ⟨i, j, hij, fun p => ?_⟩
    rw [zero_graph _ _ _ h₁, zero_graph _ _ _ h₂, hm, ht]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    · intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    · intro i
      fin_cases i <;> constructor <;> refine ⟨?_, ?_, ?_⟩
      all_goals
        first
        | solve | norm_num [squareBitangent]
        | (intro p hp
           rcases hp with rfl | rfl | rfl | rfl <;>
             norm_num [squareBitangent, squareBitangentSide, eval2])
        | (refine ⟨(-2, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-1, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-1, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-2, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(1, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(2, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(2, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(1, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
    · intro i j h
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact (h rfl).elim
        | (refine ⟨(-2, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-1, 0), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-1, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
        | (refine ⟨(-2, 1), ?_, ?_⟩ <;> (solve | norm_num [leftSquare, rightSquare, squareBitangent, eval2, Prod.mk.injEq]))
  · intro d U V u
    constructor
    · rintro ⟨c, hn, ⟨v, hv, ev⟩, hu, ⟨w, hw, ew⟩, hl⟩
      refine ⟨hn, ⟨v, w, hv, hw, by rw [dot_sub, ev, ew, sub_self]⟩, ?_⟩
      intro p q hp hq
      rw [dot_sub]
      exact sub_nonpos.mpr ((hu p hp).trans (hl q hq))
    · rintro ⟨hn, ⟨v, w, hv, hw, he⟩, hs⟩
      have heq : dot u v = dot u w := by rwa [dot_sub, sub_eq_zero] at he
      refine ⟨dot u v, hn, ⟨v, hv, rfl⟩, ?_, ⟨w, hw, heq.symm⟩, ?_⟩
      · intro p hp
        rw [heq]
        have h := hs p w hp hw
        rwa [dot_sub, sub_nonpos] at h
      · intro q hq
        have h := hs v q hv hq
        rwa [dot_sub, sub_nonpos] at h
  · intro n hn
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨k, rfl⟩
      rfl
    · rintro p ⟨k, rfl⟩
      rfl
    · intro i
      have hi := i.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      have h₀ := (quad_zero i.val i.val).2 (Or.inl rfl)
      have h₁ := (quad_zero i.val (i.val + 1)).2 (Or.inr rfl)
      have ev₀ := (eval_v3 i.val i.val).trans h₀
      have ev₁ := (eval_v3 i.val (i.val + 1)).trans h₁
      have ew₀ := (eval_w3 i.val i.val).trans h₀
      have ew₁ := (eval_w3 i.val (i.val + 1)).trans h₁
      refine ⟨?_, ?_, ev₀, ev₁, ew₀, ew₁, ?_, ?_⟩
      · refine ⟨Or.inr (Or.inl one_ne_zero), ⟨v3 i.val, ⟨k, rfl⟩, ev₀⟩, ?_⟩
        rintro p ⟨l, rfl⟩
        exact (eval_v3 i.val l.val).symm ▸ quad_nonneg i.val l.val
      · refine ⟨Or.inr (Or.inl one_ne_zero), ⟨w3 i.val, ⟨k, rfl⟩, ew₀⟩, ?_⟩
        rintro p ⟨l, rfl⟩
        exact (eval_w3 i.val l.val).symm ▸ quad_nonneg i.val l.val
      · exact fun he => adjacent (i := i.val) rfl rfl (congrArg Prod.fst he)
      · exact fun he => adjacent (i := i.val) rfl rfl (congrArg Prod.fst he)
    · intro i j hij
      obtain ⟨k, hi, hj⟩ := pick i j hij
      refine ⟨v3 k.val, ⟨k, rfl⟩, ?_⟩
      rw [eval_v3, eval_v3]
      exact fun he => hj (he.mp hi)
  · intro W hw P S h
    let V : ℚ × ℚ → Prop := fun p => ∃ z, W (p.1, p.2, z)
    have ht (i : Fin 3) : IsTangent2 V (P i).1 (P i).2 0 (S i) := by
      obtain ⟨hn, ⟨p, hp, ep⟩, hs⟩ := h i
      refine ⟨?_, ⟨(p.1, p.2.1), ⟨p.2.2, ?_⟩, ?_⟩, ?_⟩
      · simpa using hn
      · simpa only [Prod.mk.eta] using hp
      · simpa [eval3, eval2] using ep
      · rintro q ⟨z, hz⟩
        simpa [eval3, eval2] using hs (q.1, q.2, z) hz
    have hb (i : Fin 3) : (P i).2 ≠ 0 := by
      intro hz
      obtain ⟨hn, ⟨p, hp, ep⟩, _⟩ := ht i
      obtain ⟨z, hz'⟩ := hp
      have hx : p.1 ≠ 0 := (hw _ hz').ne'
      have ha := hn.resolve_right (fun hne => hne hz)
      simp [eval2, hz, ha, hx] at ep
    let C : Fin 3 → Bool := fun i => side (P i).2 (S i)
    obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt C (by decide)
    change side (P i).2 (S i) = side (P j).2 (S j) at hc
    have gh (k : Fin 3) : graph V (slope (P k).1 (P k).2) 0 (side (P k).2 (S k)) := by
      simpa [height] using tangent_graph (hb k) (ht k)
    have hm := (graph_unique (U := fun p => p = (0, 0))
      (s := true)
      (by rintro p rfl q ⟨z, hz⟩; exact hw _ hz)
      (origin_graph _ _) (origin_graph _ _) (gh i) (hc ▸ gh j)).1
    refine ⟨i, j, hij, fun p => ?_⟩
    have he (k : Fin 3) :
        eval3 (P k).1 (P k).2 0 0 p = 0 ↔
          p.2.1 = slope (P k).1 (P k).2 * p.1 := by
      simpa [eval3, eval2, height] using
        zero_graph (P k).1 (P k).2 0 (hb k) (p.1, p.2.1)
    rw [he i, he j, hm]
  · intro U V p q r hpq hpr hqr hp hq hr
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact Or.inl ⟨p, q, hpq, hp, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨p, q, hpq, hp, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨p, r, hpr, hp, hr, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨q, r, hqr, hq, hr, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact Or.inl ⟨q, r, hqr, hq, hr, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨p, r, hpr, hp, hr, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨p, q, hpq, hp, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨p, q, hpq, hp, hq, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · intro n hn
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨k, rfl⟩
      change 1 ≤ (k.val : ℚ) + 1
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · rintro p ⟨k, rfl⟩
      rfl
    · intro i j
      have hi := i.isLt
      have hj := j.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      let l : Fin n := ⟨j.val, by omega⟩
      have ev₀ := (eval_v4 i.val j.val i.val).trans
        (mul_eq_zero_of_right _ ((quad_zero _ _).2 (Or.inl rfl)))
      have ev₁ := (eval_v4 i.val j.val (i.val + 1)).trans
        (mul_eq_zero_of_right _ ((quad_zero _ _).2 (Or.inr rfl)))
      have ew₀ := (eval_w4 i.val j.val j.val).trans
        (mul_eq_zero_of_right _ ((quad_zero _ _).2 (Or.inl rfl)))
      have ew₁ := (eval_w4 i.val j.val (j.val + 1)).trans
        (mul_eq_zero_of_right _ ((quad_zero _ _).2 (Or.inr rfl)))
      have hh : (hyper4 i.val j.val).1.2 ≠ 0 := (weight_pos j.val).ne'
      refine ⟨?_, ?_, ev₀, ev₁, ew₀, ew₁, ?_, ?_⟩
      · refine ⟨Or.inr (Or.inl hh), ⟨v4 i.val, ⟨k, rfl⟩, ev₀⟩, ?_⟩
        rintro p ⟨k', rfl⟩
        exact (eval_v4 i.val j.val k'.val).symm ▸
          mul_nonneg (weight_pos j.val).le (quad_nonneg i.val k'.val)
      · refine ⟨Or.inr (Or.inl hh), ⟨w4 j.val, ⟨l, rfl⟩, ew₀⟩, ?_⟩
        rintro p ⟨l', rfl⟩
        exact (eval_w4 i.val j.val l'.val).symm ▸
          mul_nonneg (weight_pos i.val).le (quad_nonneg j.val l'.val)
      · exact fun he => adjacent (i := i.val) rfl rfl (congrArg (fun p => p.1.1) he)
      · exact fun he => adjacent (i := j.val) rfl rfl (congrArg (fun p => p.2.1) he)
    · intro i j i' j' h
      rcases h with hi | hj
      · obtain ⟨k, h₀, h₁⟩ := pick i i' hi
        refine ⟨v4 k.val, Or.inl ⟨k, rfl⟩, ?_⟩
        rw [eval_v4, eval_v4, mul_eq_zero_iff_left (weight_pos j.val).ne',
          mul_eq_zero_iff_left (weight_pos j'.val).ne']
        exact fun he => h₁ (he.mp h₀)
      · obtain ⟨k, h₀, h₁⟩ := pick j j' hj
        refine ⟨w4 k.val, Or.inr ⟨k, rfl⟩, ?_⟩
        rw [eval_w4, eval_w4, mul_eq_zero_iff_left (weight_pos i.val).ne',
          mul_eq_zero_iff_left (weight_pos i'.val).ne']
        exact fun he => h₁ (he.mp h₀)
