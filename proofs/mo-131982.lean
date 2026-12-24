import OMAStatements.S_mo_131982
open Lean.Grind OMA.S_mo_131982

theorem OMA.solution : type_of% @OMA.S_mo_131982.main := by
  intro K _ D hD0 hadd hDD n a b
  have hneg : ∀ x, D (-x) = -D x := by
    intro x
    have := hadd x (-x)
    simp only [AddCommGroup.add_neg_cancel, hD0] at this
    grind
  have hsub : ∀ x y, D (x - y) = D x - D y := by
    intro x y
    rw [AddCommGroup.sub_eq_add_neg, hadd, hneg, AddCommGroup.sub_eq_add_neg]
  -- partial sums for i ≤ n
  have h5 : ∀ i, i ≤ n →
      D (total b i) + total (dEdge D n a b) i = a i - a 0 := by
    intro i
    induction i with
    | zero => intro _; simp only [total, hD0]; grind
    | succ k ih =>
      intro hk
      have := ih (by omega)
      simp only [total, dEdge, edge, hadd, if_neg (show k ≠ n by omega)]
      grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [dEdge, edge]
    split <;> simp only [hsub, hDD] <;> grind
  · intro c
    have : ∀ m, m ≤ n → total (incl n c) m = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [total, incl, if_neg (show k ≠ n by omega), ih (by omega)]
        grind
    simp only [total, incl, if_pos rfl, this n (Nat.le_refl n)]
    grind
  · have := h5 n (Nat.le_refl n)
    simp only [total, dEdge, edge, if_pos rfl, hadd, hsub] at this ⊢
    grind
  · intro x c i
    simp only [dEdge, edge, incl]
    split <;> grind
  · intro i hi
    refine ⟨h5 i hi, ?_⟩
    simp only [edge, incl]
    split
    · subst_vars; simp only [total]; grind
    · simp only [total]; grind
  · intro A d f g
    constructor
    · intro h
      refine ⟨fun x => (Prod.mk.inj (h x)).1, fun x => ?_⟩
      have := (Prod.mk.inj (h x)).2
      grind
    · rintro ⟨h1, h2⟩ x
      have := h2 x
      rw [h1]
      congr 1
      grind
