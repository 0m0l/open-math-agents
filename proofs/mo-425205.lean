import OMAStatements.S_mo_425205

/-!
The first family has the three triples containing 1 on a four-element ground set.
The second family consists of {2,3}. Each triangle in the resulting complex has
an edge occurring in no other triangle, so the degree-two boundary is injective.

Source question: MathOverflow 425205, Marcel K. Goh.
Credit: parton69, Codex gpt-6.
-/

namespace SimplicialFamilyCounterexample

open OMA.S_mo_425205

private def label (v : Fin 4) : Finset (Fin 4) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2}] v

private theorem label_injective : Function.Injective label := by
  decide

private theorem triples_present :
    ∀ A : Finset (Fin 4), (0 : Fin 4) ∈ A → A.card = 3 → ∃ v, label v = A := by
  decide

private theorem second_family :
    ∀ v, ¬ First label 0 3 v → (2 : Fin 4) ∈ label v ∧ (0 : Fin 4) ∉ label v := by
  decide

private theorem pair_hits :
    ∀ T : Finset (Fin 4), T.card = 3 - 1 → (∀ v ∈ T, First label 0 3 v) →
      ∃ w, ¬ First label 0 3 w ∧ ∀ v ∈ T, (label v ∩ label w).Nonempty := by
  decide

private theorem free_edges :
    ∀ cell : Faces label 3, ∃ face : Faces label 2,
      boundaryEntry label 2 face cell ≠ 0 ∧
      ∀ other : Faces label 3, other ≠ cell → boundaryEntry label 2 face other = 0 := by
  letI : DecidableEq (Faces label 3) := inferInstanceAs
    (DecidableEq {vertices : Finset (Fin 4) // IsFace label 3 vertices})
  decide

private lemma boundary_injective : Function.Injective (boundary label 2) := by
  intro x y h
  funext cell
  obtain ⟨face, hne, hfree⟩ := free_edges cell
  have isolate (z : Faces label 3 → ℤ) :
      boundary label 2 z face = boundaryEntry label 2 face cell * z cell := by
    change (∑ other : Faces label 3, boundaryEntry label 2 face other * z other) = _
    apply Finset.sum_eq_single cell
    · intro other _ hother
      rw [hfree other hother, zero_mul]
    · simp
  have hface := congrFun h face
  rw [isolate x, isolate y] at hface
  exact mul_left_cancel₀ hne hface

private lemma cycles_subsingleton : Subsingleton ↥(Cycles label 2) := by
  constructor
  intro x y
  apply Subtype.ext
  apply boundary_injective
  have hx : boundary label 2 x.val = 0 := x.property
  have hy : boundary label 2 y.val = 0 := y.property
  rw [hx, hy]

private lemma homology_subsingleton : Subsingleton (ReducedHomology label 2) := by
  letI := cycles_subsingleton
  constructor
  intro x y
  obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Subsingleton.elim x₀ y₀]

theorem counterexample : ¬ (type_of% @OMA.S_mo_425205.main) := by
  intro h
  have hpmax : ∀ q : ℕ, q.Prime → q ≤ 4 → q ≤ 3 := by
    intro q hq hle
    by_contra! hgt
    have heq : q = 4 := by omega
    subst q
    exact (by decide : ¬ Nat.Prime 4) hq
  obtain ⟨e⟩ := h 3 4 4 (by decide) (by decide) 2 (by decide) hpmax label
    label_injective triples_present second_family pair_hits 2
  change ReducedHomology label 2 ≃ₗ[ℤ] (Fin 1 → ℤ) at e
  letI := homology_subsingleton
  have he := congrArg e (Subsingleton.elim (e.symm 0) (e.symm (fun _ => 1)))
  rw [e.apply_symm_apply, e.apply_symm_apply] at he
  exact zero_ne_one (congrFun he 0)

end SimplicialFamilyCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425205.main) :=
  SimplicialFamilyCounterexample.counterexample
