import OMAStatements.S_mo_446513

/-! Compose piecewise affine order automorphisms to interpolate the finite ordered tuples. -/
theorem OMA.solution : type_of% @OMA.S_mo_446513.main := by
  let hf (a r x : ℚ) : ℚ := if x ≤ a then x else a + r * (x - a)
  have b {a r x : ℚ} (h : x ≤ a) : hf a r x = x := if_pos h
  have c {a r x : ℚ} (h : a < x) : hf a r x = a + r * (x - a) := if_neg (not_le.mpr h)
  have d (a : ℚ) {r : ℚ} (hr : 0 < r) : StrictMono (hf a r) := by
    intro x y hxy
    show hf a r x < hf a r y
    rcases le_or_gt x a with hx | hx
    · rw [b hx]
      rcases le_or_gt y a with hy | hy
      · rw [b hy]
        exact hxy
      · rw [c hy]
        have := mul_pos hr (sub_pos.mpr hy)
        linarith
    · rw [c hx, c (lt_trans hx hxy)]
      have := mul_pos hr (sub_pos.mpr hxy)
      nlinarith
  have e (a : ℚ) {r : ℚ} (hr : 0 < r) (x : ℚ) : hf a r (hf a r⁻¹ x) = x := by
    rcases le_or_gt x a with hx | hx
    · rw [b hx, b hx]
    · have h0 := mul_pos (inv_pos.mpr hr) (sub_pos.mpr hx)
      have h1 : a < a + r⁻¹ * (x - a) := by linarith
      have h2 : r * (r⁻¹ * (x - a)) = x - a := by
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [c hx, c h1, add_sub_cancel_left, h2]
      ring
  let Idx : Type := ℚ × {r : ℚ // 0 < r}
  let G (p : Idx) : ℚ ≃o ℚ :=
    StrictMono.orderIsoOfRightInverse (hf p.1 p.2.1) (d p.1 p.2.2) (hf p.1 p.2.1⁻¹)
      (e p.1 p.2.2)
  have f (p : Idx) (x : ℚ) : G p x = hf p.1 p.2.1 x := rfl
  let j (p : Idx) : Idx := (p.1, ⟨p.2.1⁻¹, inv_pos.mpr p.2.2⟩)
  have q (p : Idx) : (G p)⁻¹ = G (j p) := by
    refine inv_eq_of_mul_eq_one_right (DFunLike.ext _ _ fun x => ?_)
    show hf p.1 p.2.1 (hf p.1 p.2.1⁻¹ x) = x
    exact e p.1 p.2.2 x
  let F (l : List Idx) : ℚ ≃o ℚ := (l.map G).prod
  let U : Subgroup (ℚ ≃o ℚ) := {
    carrier := Set.range F
    mul_mem' := by
      rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
      exact ⟨l ++ m, by unfold F; rw [List.map_append, List.prod_append]⟩
    one_mem' := ⟨[], rfl⟩
    inv_mem' := by
      rintro _ ⟨l, rfl⟩
      refine ⟨(l.map j).reverse, ?_⟩
      have h : (l.map j).map G = (l.map G).map (fun x => x⁻¹) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ => (q p).symm
      unfold F
      rw [List.prod_inv_reverse, List.map_reverse, h] }
  have u (p : Idx) : G p ∈ U := ⟨[p], by unfold F; simp⟩
  have v : Countable U := by
    have h : Countable (Set.range F) := (Set.countable_range F).to_subtype
    exact h
  have w (n : ℕ) (s t : Fin n → ℚ) (hs : StrictMono s) (ht : StrictMono t) (k : ℕ) :
      ∃ g ∈ U, ∀ i : Fin n, i.val < k → g (s i) = t i := by
    induction k with
    | zero => exact ⟨1, U.one_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨g, hg, hgk⟩ := ih
      by_cases hk : k < n
      · obtain ⟨x, hx⟩ : ∃ x : ℚ, x = g (s ⟨k, hk⟩) := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y : ℚ, y = t ⟨k, hk⟩ := ⟨_, rfl⟩
        have ha : ∃ a : ℚ, a < x ∧ a < y ∧ ∀ i : Fin n, i.val < k → t i ≤ a := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact ⟨min x y - 1, by linarith [min_le_left x y], by linarith [min_le_right x y],
              fun i hi => by omega⟩
          · have hk1 : k - 1 < n := by omega
            refine ⟨t ⟨k - 1, hk1⟩, ?_, ?_, ?_⟩
            · have h1 : g (s ⟨k - 1, hk1⟩) = t ⟨k - 1, hk1⟩ :=
                hgk ⟨k - 1, hk1⟩ (show k - 1 < k by omega)
              have h2 : g (s ⟨k - 1, hk1⟩) < g (s ⟨k, hk⟩) :=
                g.strictMono (hs (Fin.mk_lt_mk.mpr (by omega)))
              rw [hx, ← h1]
              exact h2
            · rw [hy]
              exact ht (Fin.mk_lt_mk.mpr (by omega))
            · intro i hi
              exact ht.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
        obtain ⟨a, hax, hay, hat⟩ := ha
        have hr : 0 < (y - a) / (x - a) := div_pos (by linarith) (by linarith)
        refine ⟨G (a, ⟨(y - a) / (x - a), hr⟩) * g, U.mul_mem (u _) hg, fun i hi => ?_⟩
        show hf a ((y - a) / (x - a)) (g (s i)) = t i
        rcases Nat.lt_or_ge i.val k with h | h
        · rw [hgk i h]
          exact b (hat i h)
        · have hi' : i = ⟨k, hk⟩ := Fin.ext (by show i.val = k; omega)
          rw [hi', ← hx, ← hy, c hax]
          have hne : x - a ≠ 0 := by linarith
          have h1 : (y - a) / (x - a) * (x - a) = y - a := div_mul_cancel₀ _ hne
          rw [h1]
          ring
      · exact ⟨g, hg, fun i hi => hgk i (by have := i.isLt; omega)⟩
  have z (x : ℚ) :
      (x ≤ 0 ∧ hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = x) ∨
      (0 < x ∧ x ≤ 1 ∧ hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = 2 * x) ∨
      (1 < x ∧ x ≤ 3 ∧ hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = (x + 3) / 2) ∨
      (3 < x ∧ hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = x) := by
    rcases le_or_gt x 0 with h0 | h0
    · have e1 : hf 0 2 x = x := b h0
      have e2 : hf 2 (1 / 4) x = x := b (by linarith)
      have e3 : hf 3 2 x = x := b (by linarith)
      exact Or.inl ⟨h0, by rw [e1, e2, e3]⟩
    · have e1 : hf 0 2 x = 2 * x := (c h0).trans (by ring)
      rcases le_or_gt x 1 with h1 | h1
      · have e2 : hf 2 (1 / 4) (2 * x) = 2 * x := b (by linarith)
        have e3 : hf 3 2 (2 * x) = 2 * x := b (by linarith)
        exact Or.inr (Or.inl ⟨h0, h1, by rw [e1, e2, e3]⟩)
      · have e2 : hf 2 (1 / 4) (2 * x) = (x + 3) / 2 :=
          (c (show (2 : ℚ) < 2 * x by linarith)).trans (by ring)
        rcases le_or_gt x 3 with h3 | h3
        · have e3 : hf 3 2 ((x + 3) / 2) = (x + 3) / 2 := b (by linarith)
          exact Or.inr (Or.inr (Or.inl ⟨h1, h3, by rw [e1, e2, e3]⟩))
        · have e3 : hf 3 2 ((x + 3) / 2) = x :=
            (c (show (3 : ℚ) < (x + 3) / 2 by linarith)).trans (by ring)
          exact Or.inr (Or.inr (Or.inr ⟨h3, by rw [e1, e2, e3]⟩))

  refine ⟨U, v, ?_, ?_⟩
  · intro n s t hs ht
    obtain ⟨g, hg, h⟩ := w n s t hs ht n
    exact ⟨g, hg, fun i => h i i.isLt⟩
  · refine ⟨G (3, ⟨2, by norm_num⟩) * G (2, ⟨1 / 4, by norm_num⟩) * G (0, ⟨2, by norm_num⟩),
      U.mul_mem (U.mul_mem (u _) (u _)) (u _), 0, 3, by norm_num, ?_, ?_⟩
    · intro x hx
      show hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = x
      rw [Set.mem_Ioo, not_and, not_lt] at hx
      rcases z x with ⟨_, h⟩ | ⟨h0, h1, _⟩ | ⟨h1, h3, h⟩ | ⟨_, h⟩
      · exact h
      · have := hx h0
        linarith
      · have := hx (by linarith)
        rw [h]
        linarith
      · exact h
    · intro x hx
      show hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) ≠ x
      obtain ⟨hx0, hx3⟩ := hx
      rcases z x with ⟨h0, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h3, _⟩
      · linarith
      · rw [h]
        intro hh
        linarith
      · rw [h]
        intro hh
        linarith
      · linarith
