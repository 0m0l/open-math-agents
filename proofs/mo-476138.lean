import OMAStatements.S_mo_476138

open MeasureTheory
open OMA.S_mo_476138

private theorem shift_add (n m : ℤ) (x : Base) :
    shift (n + m) x = shift n (shift m x) := by
  simp [shift, add_assoc]

private theorem shift_zero (x : Base) : shift 0 x = x := by simp [shift]

private theorem shift_inv (n : ℤ) (x : Base) :
    shift (-n) (shift n x) = x := by rw [← shift_add, neg_add_cancel, shift_zero]

private theorem preserves (n : ℤ) :
    MeasurePreserving (shift n) (Measure.count : Measure Base) Measure.count := by
  have hm (m : ℤ) : Measurable (shift m) := Measurable.of_discrete
  have hle (m : ℤ) : Measure.map (shift m) (Measure.count : Measure Base) ≤ Measure.count :=
    (Function.LeftInverse.injective (shift_inv m)).map_count_le (hm m)
  refine ⟨hm n, le_antisymm (hle n) ?_⟩
  have hi := Measure.map_mono (hle (-n)) (hm n)
  rw [Measure.map_map (hm n) (hm (-n))] at hi
  have he : shift n ∘ shift (-n) = id := by
    funext x
    simpa using shift_inv (-n) x
  simpa [he] using hi

private def h (x : Base) : ℝ := if x.1 = 0 then 0 else 1

private def a (n : ℤ) (x : Base) : ℝ := h (shift n x) - h x

private def b (n : ℤ) (_ : Base) : ℝ := n

private def translate : (Base × ℝ) ≃ (Base × ℝ) where
  toFun x := (x.1, x.2 + h x.1)
  invFun x := (x.1, x.2 - h x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem OMA.solution : type_of% @OMA.S_mo_476138.main := by
  refine ⟨preserves, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    simp only [a, shift_add]
    ring
  · intro n m x
    simp [b]
  · intro he
    have ht := congrFun (congrFun he 1) ((0 : ZMod 2), false)
    norm_num [a, h, shift] at ht
  · intro he
    have ht := congrFun (congrFun he 1) ((0 : ZMod 2), false)
    norm_num [b] at ht
  · have hm : Measurable h := Measurable.of_discrete
    refine ⟨translate, measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst)),
      measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst)), ?_⟩
    intro n x
    refine Prod.ext rfl ?_
    change (0 : ℝ) + x.2 + h (shift n x.1) =
      h (shift n x.1) - h x.1 + (x.2 + h x.1)
    ring
  · rintro ⟨e, he⟩
    let x : Base × ℝ := (((0 : ZMod 2), false), 0)
    have hfix : skew 0 2 x = x := by
      change ((((2 : ℤ) : ZMod 2) + 0, false), (0 : ℝ) + 0) = ((0, false), 0)
      have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [htwo]
      simp
    have ht := congrArg Prod.snd (he 2 x)
    rw [hfix] at ht
    change (e x).2 = (2 : ℝ) + (e x).2 at ht
    linarith
  · intro F hF n x
    exact ⟨hF n x.1, hF n x.1⟩
