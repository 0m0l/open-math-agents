import OMAStatements.S_mo_486250

-- Reduction mo-486250.R1 of Is there a pair of non-isomorphic torsion-free hyperbolic groups that have isomorphic von Neumann algebras?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The witnesses are the free groups of rank 2 and 3.

* `H1` is the free group factor isomorphism `L(F_2) ≅ L(F_3)`, stated for the
  group von Neumann algebra of the statement file (the commutant of the right
  translations on `ℓ²(G)`). This is the deep part.
* `H2` says that finitely generated free groups satisfy the four-point
  criterion of the statement file. It is elementary (the Cayley graph of a free
  group on its basis is a tree) but needs the exact word metric.

`main` chooses the two groups and proves the remaining three clauses:
free groups are torsion-free (Mathlib's `IsMulTorsionFree` instance), and
`F_2` and `F_3` are not isomorphic (a group isomorphism of free groups gives a
bijection of the bases, `Equiv.ofFreeGroupEquiv`).
-/

namespace OMA.R_mo_486250_R1

/-- The free group factors of rank 2 and 3 are isomorphic as star algebras. -/
def H1 : Prop :=
  Nonempty (↥(OMA.S_mo_486250.groupVonNeumann (FreeGroup (Fin 2))) ≃⋆ₐ[ℂ]
    ↥(OMA.S_mo_486250.groupVonNeumann (FreeGroup (Fin 3))))

/-- Free groups of finite rank are word hyperbolic. -/
def H2 : Prop :=
  ∀ n : ℕ, OMA.S_mo_486250.wordHyperbolic (FreeGroup (Fin n))

lemma freeGroup_torsionFree (α : Type) (g : FreeGroup α) (k : ℕ) (hk : 0 < k)
    (h : g ^ k = 1) : g = 1 := by
  have hinj : Function.Injective fun x : FreeGroup α => x ^ k :=
    pow_left_injective (M := FreeGroup α) hk.ne'
  apply hinj
  simpa using h

lemma freeGroup_two_three_not_iso :
    ¬ Nonempty (FreeGroup (Fin 2) ≃* FreeGroup (Fin 3)) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr (Equiv.ofFreeGroupEquiv e)
  simp at h

theorem main : H1 → H2 → type_of% @OMA.S_mo_486250.main := by
  intro h1 h2
  exact ⟨FreeGroup (Fin 2), FreeGroup (Fin 3), inferInstance, inferInstance,
    h2 2, h2 3, freeGroup_torsionFree (Fin 2), freeGroup_torsionFree (Fin 3),
    freeGroup_two_three_not_iso, h1⟩

end OMA.R_mo_486250_R1
