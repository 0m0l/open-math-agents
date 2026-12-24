import OMAStatements.S_mo_401912

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_401912_R1

open FirstOrder FirstOrder.Language OMA.S_mo_401912

private theorem realize_formula_relabel {M : Type} [LSet.Structure M]
    {α β : Type} {k : ℕ} (φ : LSet.Formula α) (g : α → β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  change _ ↔ BoundedFormula.Realize φ _ default
  have hx : xs ∘ Fin.castAdd 0 = xs := by
    funext i
    exact congrArg xs (Fin.ext rfl)
  have hy : xs ∘ Fin.natAdd k = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  rw [hx, hy]

private theorem realize_two {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 2)) (a b : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b] = ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private theorem realize_three {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 3)) (a b c : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private theorem reflection_iff {M : Type} [LSet.Structure M] :
    M ⊨ expStrictMono ↔ ∀ (m n pm pn : M),
      isPowerSetF.Realize ![pm, m] → isPowerSetF.Realize ![pn, n] →
      cardLtF.Realize ![pm, pn] → cardLtF.Realize ![m, n] := by
  change BoundedFormula.Realize expStrictMono default (![] : Fin 0 → M) ↔ _
  simp only [expStrictMono, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, isPowerSet, cardLt, realize_two, bv, Sum.elim_inr]
  constructor
  · intro h m n pm pn ha hb hc
    exact h m n pm pn ⟨⟨ha, hb⟩, hc⟩
  · rintro h m n pm pn ⟨⟨ha, hb⟩, hc⟩
    exact h m n pm pn ha hb hc

private theorem injection_of_lt {M : Type} [LSet.Structure M] {a b : M}
    (h : cardLtF.Realize ![a, b]) : ∃ f : M, injectionF.Realize ![f, a, b] := by
  have hh := (BoundedFormula.realize_inf.mp h).1
  simp only [BoundedFormula.realize_ex, injection, realize_three, bv, fv,
    Sum.elim_inr, Sum.elim_inl] at hh
  obtain ⟨f, hf⟩ := hh
  have he : Fin.snoc (α := fun _ : Fin 1 => M) default f 0 = f :=
    Fin.snoc_last (α := fun _ : Fin 1 => M) f default
  exact ⟨f, by simpa only [he, Matrix.cons_val_zero, Matrix.cons_val_one] using hf⟩

/-- The comparable case. The choice alternative supplies comparability internally
by the well-ordering theorem. An injection induces an injection of power sets by
sending each subset to its direct image (using Separation and Replacement). -/
def H1 : Prop :=
  ∀ (M : Type) [LSet.Structure M] [Nonempty M] [M ⊨ ZF] (m n pm pn : M),
    ((M ⊨ AC) ∨ (∃ f : M, injectionF.Realize ![f, m, n]) ∨
      (∃ f : M, injectionF.Realize ![f, n, m])) →
    isPowerSetF.Realize ![pm, m] → isPowerSetF.Realize ![pn, n] →
    cardLtF.Realize ![pm, pn] → cardLtF.Realize ![m, n]

/-- The open remainder: in a model where Choice fails (equivalently, with a
non-well-orderable set), find incomparable exponents with strictly ordered power sets. -/
def H2 : Prop :=
  ∀ (M : Type) [LSet.Structure M] [Nonempty M] [M ⊨ ZF],
    ¬ (M ⊨ AC) → ∃ (m n pm pn : M),
      isPowerSetF.Realize ![pm, m] ∧ isPowerSetF.Realize ![pn, n] ∧
      cardLtF.Realize ![pm, pn] ∧
      (¬ ∃ f : M, injectionF.Realize ![f, m, n]) ∧
      (¬ ∃ f : M, injectionF.Realize ![f, n, m])

theorem main : H1 → H2 → type_of% @OMA.S_mo_401912.main := by
  intro h₁ h₂
  apply Theory.models_sentence_iff.mpr
  intro M
  apply (Sentence.realize_iff (M := M)).mpr
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, n, pm, pn, hm, hn', hp, hmn, _⟩ := h₂ M hn
    exact hmn (injection_of_lt (reflection_iff.mp h m n pm pn hm hn' hp))
  · intro hc
    exact reflection_iff.mpr fun m n pm pn => h₁ M m n pm pn (Or.inl hc)

end OMA.R_mo_401912_R1
