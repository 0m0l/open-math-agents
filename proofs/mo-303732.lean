import OMAStatements.S_mo_303732

open OMA.S_mo_303732
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_303732.main := by
  classical
  intro p _ hp ω hω
  let w : ZMod p → ℂ := weight ω
  have w0 : w 0 = 1 := by simp [w, weight]
  have w1 : w 1 = ω := by
    simp [w, weight, ZMod.val_one'' (by omega : p ≠ 1)]
  have wadd (x y : ZMod p) : w (x+y) = w x * w y := by
    dsimp [w, weight]
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hω.eq_orderOf] using pow_mod_orderOf ω (x.val + y.val)
  have winv (x : ZMod p) : w x * w (-x) = 1 := by
    rw [← wadd, add_neg_cancel, w0]
  have wn (x : ZMod p) (hx : x ≠ 0) : w x ≠ 1 :=
    hω.pow_ne_one_of_pos_of_lt (fun h => hx ((ZMod.val_eq_zero x).mp h)) (ZMod.val_lt x)
  have sw : (∑ x, w x) = 0 := by
    have he : (∑ x, w (x+1)) = ∑ x, w x :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) w
    simp_rw [wadd, w1, ← Finset.sum_mul] at he
    have hm : (∑ x, w x) * (ω-1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr (hω.ne_one (by omega)))
  let g : ZMod p → ℂ := fun x => 1 - w (-x)
  have g0 : g 0 = 0 := by simp [g, w0]
  have gn (x : ZMod p) (hx : x ≠ 0) : g x ≠ 0 := by
    exact sub_ne_zero.mpr (Ne.symm (wn (-x) (neg_ne_zero.mpr hx)))
  have sg : (∑ x, g x) = (p : ℂ) := by
    have he : (∑ x, w (-x)) = ∑ x, w x := Equiv.sum_comp (Equiv.neg (ZMod p)) w
    simp [g, Finset.sum_sub_distrib, he, sw, ZMod.card]
  have wg (x : ZMod p) : w x * g x = w x - 1 := by
    dsimp [g]
    rw [mul_sub, mul_one, winv]
  have rel (x : ZMod p) : w x * g x + g (-x) = 0 := by
    rw [wg]
    simp [g]
  let A := Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))
  let B := Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y))
  let D := Finset.univ.image (fun x : ZMod p => (x, x))
  let S := A ∪ B ∪ D
  have memS (x y : ZMod p) : (x,y) ∈ S ↔ y = 0 ∨ x = 0 ∨ x = y := by
    simp [S, A, B, D, or_assoc, eq_comm]
  have ca : A.card = p := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
    exact ZMod.card p
  have cb : B.card = p := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
    exact ZMod.card p
  have cd : D.card = p := by
    dsimp [D]
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
    exact ZMod.card p
  have ci : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨(0,0), by simp [A,B]⟩
  have cs : S.card < 3*p := by
    have h := Finset.card_union_add_card_inter A B
    have h' := Finset.card_union_le (A ∪ B) D
    dsimp [S]
    omega
  let f : ZMod p × ZMod p → ℂ := fun z =>
    (if z.2 = 0 then g z.1 else 0) +
    (if z.1 = 0 then g z.2 else 0) -
    (if z.1 = z.2 then g z.1 else 0) -
    (if z.1 = 0 ∧ z.2 = 0 then (p : ℂ) else 0)
  have sym (x y : ZMod p) : f (x,y) = f (y,x) := by
    by_cases h : x = y
    · subst y; rfl
    · simp only [f, h, Ne.symm h, if_false, sub_zero, and_comm]
      ring
  have rows (y : ZMod p) : (∑ x, f (x,y)) = 0 := by
    by_cases hy : y = 0
    · subst y
      simp [f, g0, Finset.sum_sub_distrib, Finset.sum_add_distrib, sg]
    · simp [f, hy, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have axis (x : ZMod p) : f (x,0) ≠ 0 := by
    by_cases hx : x = 0
    · subst x
      simp [f, g0, Nat.ne_of_gt (by omega : 0 < p)]
    · simpa [f, hx] using gn x hx
  refine ⟨S, f, cs, ?_, rows, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ hn
    have h := not_or.mp ((memS x y).not.mp hn)
    simp [f, h.1, (not_or.mp h.2).1, (not_or.mp h.2).2]
  · intro x
    simp_rw [sym x]
    exact rows x
  · intro d
    change (∑ x, w x * f (x,x-d)) = 0
    by_cases hd : d = 0
    · subst d
      have hf (x : ZMod p) : f (x,x) = -g x - (if x = 0 then (p : ℂ) else 0) := by
        by_cases hx : x = 0
        · subst x; simp [f, g0]
        · simp [f, hx]
      simp_rw [sub_zero, hf, mul_sub, mul_neg, wg, mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      simp [sw, w0, ZMod.card]
    · have hf (x : ZMod p) : f (x,x-d) =
          (if x = d then g x else 0) + (if x = 0 then g (x-d) else 0) := by
        have hne : x ≠ x-d := by intro h; exact hd (by linear_combination h)
        have horig : ¬ (x = 0 ∧ x = d) := by
          rintro ⟨rfl,h⟩; exact hd h.symm
        simp [f, sub_eq_zero, hne, horig, hd]
      simp_rw [hf, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
      simpa [w0] using rel d
  · intro a b c hab
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (fun h => h ha)
      refine ⟨(0,c/b), (memS _ _).mpr (Or.inr (Or.inl rfl)), ?_, ?_⟩
      · simp [mul_div_cancel₀, hb, mul_comm b]
      · rw [sym]; exact axis _
    · refine ⟨(c/a,0), (memS _ _).mpr (Or.inl rfl), ?_, axis _⟩
      simp [mul_div_cancel₀, ha, mul_comm a]
