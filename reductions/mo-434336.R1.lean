import OMAStatements.S_mo_434336

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_434336_R1

open FirstOrder
open OMA.S_mo_434336 (language realStructure SetRelation)

/-- In the unary expansion, a single ring formula tests whether the whole
closed interval between the two coordinates belongs to the predicate. -/
def H1 : Prop :=
  ∃ φ : (language 1).Formula (Fin 1 ⊕ Fin 1),
    ∀ (A : Set (Fin 1 → ℝ)) (x y : Fin 1 → ℝ),
      letI := realStructure A
      φ.Realize (Sum.elim x y) ↔
        ∀ z ∈ Set.uIcc (x 0) (y 0), (fun _ : Fin 1 => z) ∈ A

/-- The remaining uniform definability problem in arities at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ φ : (language n).Formula (Fin n ⊕ Fin n),
      ∀ (A : Set (Fin n → ℝ)) (x y : Fin n → ℝ),
        letI := realStructure A
        φ.Realize (Sum.elim x y) ↔ y ∈ connectedComponentIn A x

lemma mem_interval_iff_square (a b z : ℝ) :
    z ∈ Set.uIcc a b ↔ ∃ w : ℝ, (z - a) * (b - z) = w * w := by
  have h : z ∈ Set.uIcc a b ↔ 0 ≤ (z - a) * (b - z) := by
    rw [mul_nonneg_iff]
    by_cases hab : a ≤ b
    · rw [Set.uIcc_of_le hab, Set.mem_Icc]
      constructor
      · intro ⟨h₁, h₂⟩
        exact Or.inl ⟨sub_nonneg.mpr h₁, sub_nonneg.mpr h₂⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rw [Set.uIcc_comm, Set.uIcc_of_le (le_of_not_ge hab), Set.mem_Icc]
      constructor
      · intro ⟨h₁, h₂⟩
        exact Or.inr ⟨sub_nonpos.mpr h₂, sub_nonpos.mpr h₁⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
  rw [h]
  constructor
  · intro hnonneg
    exact ⟨Real.sqrt _, (Real.mul_self_sqrt hnonneg).symm⟩
  · rintro ⟨w, hw⟩
    rw [hw]
    exact mul_self_nonneg w

/-- The formula is `∀ z w, (z - x) * (y - z) = w * w → P(z)`. -/
lemma unary_interval_formula : H1 := by
  let a : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) := .var (.inl (.inl 0))
  let b : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) := .var (.inl (.inr 0))
  let z : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) := .var (.inr 0)
  let w : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) := .var (.inr 1)
  let neg (t : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2)) :=
    Language.Term.func (L := language 1) Ring.negFunc (fun _ => t)
  let add (s t : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2)) :=
    Language.Term.func (L := language 1) Ring.addFunc (![s, t])
  let mul (s t : (language 1).Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 2)) :=
    Language.Term.func (L := language 1) Ring.mulFunc (![s, t])
  let eqn : (language 1).BoundedFormula (Fin 1 ⊕ Fin 1) 2 :=
    .equal (mul (add z (neg a)) (add b (neg z))) (mul w w)
  let pred : (language 1).BoundedFormula (Fin 1 ⊕ Fin 1) 2 :=
    .rel SetRelation.member (fun _ => z)
  refine ⟨(eqn.imp pred).all.all, ?_⟩
  intro A x y
  change (∀ s t : ℝ, (s + -(x 0)) * (y 0 + -s) = t * t →
    (fun _ : Fin 1 => s) ∈ A) ↔
    ∀ s ∈ Set.uIcc (x 0) (y 0), (fun _ : Fin 1 => s) ∈ A
  simp only [← sub_eq_add_neg]
  constructor
  · intro h s hs
    obtain ⟨t, ht⟩ := (mem_interval_iff_square _ _ _).mp hs
    exact h s t ht
  · intro h s t ht
    exact h s ((mem_interval_iff_square _ _ _).mpr ⟨t, ht⟩)

private lemma real_component_iff_interval (B : Set ℝ) (a b : ℝ) :
    b ∈ connectedComponentIn B a ↔ Set.uIcc a b ⊆ B := by
  constructor
  · intro hb
    have ha : a ∈ connectedComponentIn B a :=
      mem_connectedComponentIn ((isConnected_connectedComponentIn_iff.mp
        ⟨⟨b, hb⟩, isPreconnected_connectedComponentIn⟩))
    have hc := isPreconnected_iff_ordConnected.mp
      (isPreconnected_connectedComponentIn (F := B) (x := a))
    exact (Set.ordConnected_iff_uIcc_subset.mp hc ha hb).trans (connectedComponentIn_subset B a)
  · intro h
    have hi : IsPreconnected (Set.uIcc a b) := isPreconnected_uIcc
    exact hi.subset_connectedComponentIn Set.left_mem_uIcc h Set.right_mem_uIcc

private lemma unary_component_iff_interval (A : Set (Fin 1 → ℝ)) (x y : Fin 1 → ℝ) :
    y ∈ connectedComponentIn A x ↔
      ∀ z ∈ Set.uIcc (x 0) (y 0), (fun _ : Fin 1 => z) ∈ A := by
  let e := Homeomorph.funUnique (Fin 1) ℝ
  have he (v : Fin 1 → ℝ) : e v = v 0 := rfl
  have he' (s : ℝ) : e.symm s = fun _ => s := rfl
  have hB (s : ℝ) : s ∈ e '' A ↔ (fun _ : Fin 1 => s) ∈ A := by
    rw [← he']
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hs
      exact ⟨e.symm s, hs, e.apply_symm_apply s⟩
  have hinterval : Set.uIcc (e x) (e y) ⊆ e '' A ↔
      ∀ z ∈ Set.uIcc (x 0) (y 0), (fun _ : Fin 1 => z) ∈ A := by
    rw [he x, he y]
    simp only [Set.subset_def, hB]
  rw [← hinterval, ← real_component_iff_interval]
  by_cases hx : x ∈ A
  · rw [← e.image_connectedComponentIn hx]
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨v, hv, heq⟩
      rwa [e.injective heq] at hv
  · have hxe : e x ∉ e '' A := by
      rintro ⟨v, hv, heq⟩
      exact hx (e.injective heq ▸ hv)
    simp [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hxe]

theorem main : H1 → H2 → type_of% @OMA.S_mo_434336.main := by
  intro h₁ h₂ n hn
  by_cases hn1 : n = 1
  · subst n
    obtain ⟨φ, hφ⟩ := h₁
    refine ⟨φ, fun A x y => ?_⟩
    exact (hφ A x y).trans (unary_component_iff_interval A x y).symm
  · exact h₂ n (by omega)

end OMA.R_mo_434336_R1
