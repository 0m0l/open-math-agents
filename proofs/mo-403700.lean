import OMAStatements.S_mo_403700

open OMA.S_mo_403700

namespace OMA.P_mo_403700

lemma key (a b : ℚ) (h : 0 < a * b) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have e1 : b⁻¹ = a * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have e2 : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, mul_comm a⁻¹, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hab (inv_nonneg.mpr h.le)

lemma keys (a b : ℚ) (h : 0 < a * b) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have e1 : b⁻¹ = a * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have e2 : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, mul_comm a⁻¹, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hab (inv_pos.mpr h)

lemma pp (x y : ℚ) (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) : 0 < x * y := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact mul_pos a b
  · exact mul_pos_of_neg_of_neg a b

lemma sgn (i : I) : (0 < i.l ∧ 0 < i.r) ∨ (i.l < 0 ∧ i.r < 0) := by
  have := i.lt
  rcases i.sep with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def tt (i : I) : I where
  l := i.r⁻¹
  r := i.l⁻¹
  lt := keys _ _ (pp _ _ (sgn i)) i.lt
  sep := by
    rcases sgn i with ⟨a, b⟩ | ⟨a, b⟩
    · left; exact inv_pos.mpr b
    · right; exact inv_lt_zero'.mpr a

lemma I_ext {a b : I} (h1 : a.l = b.l) (h2 : a.r = b.r) : a = b := by
  rcases a with ⟨_, _, _, _⟩
  rcases b with ⟨_, _, _, _⟩
  simp only at h1 h2
  subst h1
  subst h2
  rfl

lemma tt_tt (i : I) : tt (tt i) = i := I_ext (inv_inv i.l) (inv_inv i.r)

lemma inside_tt {a b : I} (h : Inside a b) : Inside (tt a) (tt b) := by
  obtain ⟨h1, h2⟩ := h
  have := a.lt
  have := b.lt
  constructor
  · apply key _ _ _ h2
    apply pp
    rcases sgn a with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases sgn b with ⟨e, f⟩ | ⟨e, f⟩ <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)
      | (exfalso; linarith)
  · apply key _ _ _ h1
    apply pp
    rcases sgn a with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases sgn b with ⟨e, f⟩ | ⟨e, f⟩ <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)
      | (exfalso; linarith)

lemma wayin_tt {a b : I} (h : WayIn a b) : WayIn (tt a) (tt b) := by
  obtain ⟨h1, h2⟩ := h
  have := a.lt
  have := b.lt
  constructor
  · apply keys _ _ _ h2
    apply pp
    rcases sgn a with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases sgn b with ⟨e, f⟩ | ⟨e, f⟩ <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)
      | (exfalso; linarith)
  · apply keys _ _ _ h1
    apply pp
    rcases sgn a with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases sgn b with ⟨e, f⟩ | ⟨e, f⟩ <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)
      | (exfalso; linarith)

lemma tt_inv : Function.Involutive tt := tt_tt

def nm {F : Type} [Order.Frame F] (m : Model F) : Model F where
  v := fun i => m.v (tt i)
  total := by
    rw [tt_inv.surjective.iSup_comp m.v]
    exact m.total
  mono := fun i j h => m.mono _ _ (inside_tt h)
  inter := by
    intro i j
    refine le_trans (m.inter (tt i) (tt j)) ?_
    refine iSup₂_le fun k hk => ?_
    refine le_iSup₂_of_le (f := fun (k : I) (_ : Inside k i ∧ Inside k j) => m.v (tt k))
      (tt k) ⟨?_, ?_⟩ ?_
    · have := inside_tt hk.1
      rwa [tt_tt] at this
    · have := inside_tt hk.2
      rwa [tt_tt] at this
    · simp only [tt_tt, le_refl]
  round := by
    intro i
    refine le_trans (m.round (tt i)) ?_
    refine iSup₂_le fun k hk => ?_
    refine le_iSup₂_of_le (f := fun (k : I) (_ : WayIn k i) => m.v (tt k)) (tt k) ?_ ?_
    · have := wayin_tt hk
      rwa [tt_tt] at this
    · simp only [tt_tt, le_refl]
  glue := by
    intro i j k h1 h2 h3
    have hi := i.lt
    have hj := j.lt
    have hk := k.lt
    have hlt : (tt i).l < (tt j).r := by
      apply keys _ _ _ h3
      apply pp
      rcases sgn i with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases sgn j with ⟨c, d⟩ | ⟨c, d⟩ <;>
        rcases sgn k with ⟨e, f⟩ | ⟨e, f⟩ <;>
        first
        | (left; constructor <;> linarith)
        | (right; constructor <;> linarith)
        | (exfalso; linarith)
    have := m.glue (tt j) (tt i) (tt k) (by show j.r⁻¹ = k.r⁻¹; rw [h2])
      (by show i.l⁻¹ = k.l⁻¹; rw [h1]) hlt
    show m.v (tt k) ≤ m.v (tt i) ⊔ m.v (tt j)
    rw [sup_comm]
    exact this

end OMA.P_mo_403700

theorem OMA.solution : type_of% @OMA.S_mo_403700.main := by
  refine ⟨OMA.P_mo_403700.tt, fun i => ⟨rfl, rfl⟩, OMA.P_mo_403700.tt_inv, ?_⟩
  intro F _ m
  exact ⟨OMA.P_mo_403700.nm m, fun i => rfl⟩
