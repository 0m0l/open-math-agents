import OMAReductions.R_Erdos918_erdos_918_parts_ii_R1

universe u
open Cardinal
open scoped Ordinal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2707ecefc2c6b5e2b48cfe99df5ca2ffd68fcb5/reductions/Erdos918.erdos_918.variants.all_subgraphs.parts.ii.R1.lean#L79-L108
-- ℵ_(ω+1)が正則なので、ℵ_ω個以下の列番号に共通の狭義上界がある。
private theorem column_bound {W : Type u} (hW : #W ≤ ℵ_ ω)
    (g : W → (ℵ_ (ω + 1) : Cardinal.{u}).ord.ToType) :
    ∃ i, ∀ w, g w < i := by
  have hn : ¬ IsCofinal (Set.range g) := by
    intro h
    have hcof := (Order.cof_le h).trans (Cardinal.mk_range_le.trans hW)
    rw [Ordinal.cof_toType, (Cardinal.isRegular_aleph_add_one ω).cof_ord] at hcof
    rw [← Cardinal.succ_aleph] at hcof
    exact (Order.lt_succ _).not_ge hcof
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hn
  exact ⟨i, fun w ↦ hi _ ⟨w, rfl⟩⟩

-- 各行の対に相違が続く閾値を選び、その列番号を一度に上から抑える。
theorem OMA.solution : OMA.R_Erdos918_erdos_918_parts_ii_R1.H1 := by
  classical
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  obtain ⟨base⟩ : Nonempty I := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos _).ne'
  intro W hW F
  have hpair : #(W × W) ≤ ℵ_ ω := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hW hW).trans (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)).le
  have threshold (z : W × W) : ∃ t : I, ∀ j ≥ t,
      (∃ k : I, ∀ l ≥ k, F z.1 l ≠ F z.2 l) → F z.1 j ≠ F z.2 j := by
    by_cases h : ∃ k : I, ∀ l ≥ k, F z.1 l ≠ F z.2 l
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun j hj _ ↦ hk j hj⟩
    · exact ⟨base, fun _ _ h' ↦ False.elim (h h')⟩
  choose t ht using threshold
  obtain ⟨i, hi⟩ := column_bound hpair t
  exact ⟨i, fun j hj x y ↦ ht (x,y) j ((hi (x,y)).le.trans hj)⟩
