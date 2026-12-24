import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R3

-- Step AndrewsCurtis.andrews_curtis_conjecture.R3.H2: hypothesis H2 of reduction AndrewsCurtis.andrews_curtis_conjecture.R3
-- Credit: @sdphadke

open AndrewsCurtis Function Relation

lemma lift_agree {m n : ℕ} {e : Fin m → Fin n} {f : FreeGroup (Fin m) →* FreeGroup (Fin n)}
    {x y : RelatorTuple m} {a b : RelatorTuple n}
    (ha : ∀ i, a (e i) = f (x i)) (hb : ∀ i, b (e i) = f (y i))
    (hoff : ∀ j ∉ Set.range e, a j = b j) {l : Fin n}
    (hl : ∀ k, l = e k → x k = y k) : b l = a l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨k, rfl⟩ := h
    rw [hb k, ha k, hl k rfl]
  · exact (hoff l h).symm

theorem OMA.solution : OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3.H2 := by
  intro m n e he f u v a b huv
  revert a b
  induction huv with
  | rel x y hxy =>
    intro a b ha hb hoff
    cases hxy with
    | invert i =>
      have hbeq : b = update a (e i) (a (e i))⁻¹ := by
        funext l
        by_cases hl : l = e i
        · subst hl
          rw [update_self, hb i, ha i]
          simp
        · rw [update_of_ne hl]
          exact lift_agree ha hb hoff (fun k hk => by
            rw [update_of_ne]
            rintro rfl
            exact hl hk)
      rw [hbeq]
      exact EqvGen.rel _ _ (Move.invert a (e i))
    | multiply i j hij =>
      have hbeq : b = update a (e i) (a (e i) * a (e j)) := by
        funext l
        by_cases hl : l = e i
        · subst hl
          rw [update_self, hb i, ha i, ha j]
          simp [map_mul]
        · rw [update_of_ne hl]
          exact lift_agree ha hb hoff (fun k hk => by
            rw [update_of_ne]
            rintro rfl
            exact hl hk)
      rw [hbeq]
      exact EqvGen.rel _ _ (Move.multiply a (e i) (e j) (fun h => hij (he h)))
    | swap i j =>
      have hbeq : b = fun k => a (Equiv.swap (e i) (e j) k) := by
        funext l
        by_cases hli : l = e i
        · subst hli
          rw [Equiv.swap_apply_left, hb i, ha j]
          simp
        · by_cases hlj : l = e j
          · subst hlj
            rw [Equiv.swap_apply_right, hb j, ha i]
            simp
          · rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
            exact lift_agree ha hb hoff (fun k hk => by
              rw [Equiv.swap_apply_of_ne_of_ne]
              · rintro rfl; exact hli hk
              · rintro rfl; exact hlj hk)
      rw [hbeq]
      exact EqvGen.rel _ _ (Move.swap a (e i) (e j))
    | conjugate i w =>
      have hbeq : b = update a (e i) (f w * a (e i) * (f w)⁻¹) := by
        funext l
        by_cases hl : l = e i
        · subst hl
          rw [update_self, hb i, ha i]
          simp [map_mul, map_inv]
        · rw [update_of_ne hl]
          exact lift_agree ha hb hoff (fun k hk => by
            rw [update_of_ne]
            rintro rfl
            exact hl hk)
      rw [hbeq]
      exact EqvGen.rel _ _ (Move.conjugate a (e i) (f w))
  | refl x =>
    intro a b ha hb hoff
    have : a = b := by
      funext l
      by_cases h : l ∈ Set.range e
      · obtain ⟨k, rfl⟩ := h
        rw [ha k, hb k]
      · exact hoff l h
    rw [this]
    exact EqvGen.refl _
  | symm x y _ ih =>
    intro a b ha hb hoff
    exact EqvGen.symm _ _ (ih b a hb ha (fun j hj => (hoff j hj).symm))
  | trans x y z _ _ ih1 ih2 =>
    intro a b ha hb hoff
    classical
    let c : RelatorTuple n := fun l => if h : ∃ i, e i = l then f (y h.choose) else a l
    have hc : ∀ i, c (e i) = f (y i) := by
      intro i
      have h : ∃ k, e k = e i := ⟨i, rfl⟩
      simp only [c, dif_pos h]
      congr 1
      congr 1
      exact he h.choose_spec
    have hcoff : ∀ l ∉ Set.range e, c l = a l := by
      intro l hl
      have h : ¬ ∃ i, e i = l := by
        rintro ⟨i, rfl⟩
        exact hl ⟨i, rfl⟩
      simp only [c, dif_neg h]
    exact EqvGen.trans _ _ _
      (ih1 a c ha hc (fun j hj => (hcoff j hj).symm))
      (ih2 c b hc hb (fun j hj => by rw [hcoff j hj]; exact hoff j hj))
