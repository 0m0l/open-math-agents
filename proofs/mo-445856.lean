import OMAStatements.S_mo_445856

open OMA.S_mo_445856
open SecondArithmetic

private def inhabitedSort : Sentence := .exSet (.setEq 0 0)

private def bothBits : Sentence :=
  .conj (.exSet (.mem .zero 0)) (.exSet (.neg (.mem .zero 0)))

private lemma bits (S : Family) :
    Models S bothBits ↔ (∃ X ∈ S, 0 ∈ X) ∧ (∃ X ∈ S, 0 ∉ X) := by
  simp [Models, bothBits, Formula.holds, Term.eval]

private lemma inherited (S : Family) (h : Elementary S) (r : RealSet) :
    Models (extension S r) bothBits := by
  have full : Models Set.univ bothBits :=
    (bits _).2 ⟨⟨Set.univ, Set.mem_univ _, Set.mem_univ _⟩,
      ⟨∅, Set.mem_univ _, Set.notMem_empty _⟩⟩
  have base : Models S bothBits :=
    (h.2 0 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) bothBits).2 full
  have sub : S ⊆ extension S r := fun _ hx _ _ hs _ => hs hx
  obtain ⟨⟨X, hx, h0⟩, Y, hy, h1⟩ := (bits S).1 base
  exact (bits _).2 ⟨⟨X, sub hx, h0⟩, Y, sub hy, h1⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445856.main) := by
  intro coincide
  have one : OneEntails inhabitedSort bothBits :=
    fun S _ h r _ => inherited S h r
  obtain ⟨r, hr⟩ := (coincide _ _).1 one
  -- Include infinitely many sets, all agreeing with r at zero.
  let f : ℕ → RealSet := fun i => {k | (k = 0 ∧ 0 ∈ r) ∨ k = i+1}
  let S : Family := insert r (Set.range f)
  have same : ∀ X ∈ S, 0 ∈ X ↔ 0 ∈ r := by
    rintro X (rfl | ⟨i, rfl⟩)
    · rfl
    · simp [f]
  have hp : Models S inhabitedSort := by
    simp only [Models, inhabitedSort, Formula.holds]
    exact ⟨r, Set.mem_insert _ _, trivial⟩
  obtain ⟨⟨X, hx, h0⟩, Y, hy, h1⟩ := (bits S).1
    (hr S ((Set.countable_range f).insert r) (Set.mem_insert _ _) hp)
  exact h1 ((same Y hy).2 ((same X hx).1 h0))
