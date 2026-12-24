import OMAStatements.S_mo_445856

open OMA.S_mo_445856.SecondArithmetic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445856.main) := by
  intro h
  let p : Sentence := .eq .zero .zero
  let q : Sentence := .exSet (.exSet (.neg (.setEq 0 (Fin.succ (0 : Fin 1)))))
  have hp (S : Family) : Models S p := rfl
  have hq (S : Family) : Models S q ↔ ∃ X ∈ S, ∃ Y ∈ S, Y ≠ X := by
    simp [q, Models, Formula.holds]
  have ho : OneEntails p q := by
    intro S _ _ r _
    have hconst (c : ℕ) : TuringReducible (fun _ => Part.some c) (oracle r) :=
      (Partrec.const' (Part.some c)).turingReducible
    have he : oracle (∅ : RealSet) = fun _ => Part.some 0 := by
      funext k
      simp [oracle]
    have hu : oracle (Set.univ : RealSet) = fun _ => Part.some 1 := by
      funext k
      simp [oracle]
    apply (hq _).2
    refine ⟨∅, ?_, Set.univ, ?_, ?_⟩
    · intro I hI _ hr
      exact hI.2.1 r hr _ (he.symm ▸ hconst 0)
    · intro I hI _ hr
      exact hI.2.1 r hr _ (hu.symm ▸ hconst 1)
    · intro heq
      have hz : (0 : ℕ) ∈ (Set.univ : RealSet) := Set.mem_univ _
      simpa [heq] using hz
  obtain ⟨r, hr⟩ := (h p q).mp ho
  have hsingle : Models ({r} : Family) q :=
    hr {r} (Set.countable_singleton r) (by simp) (hp _)
  obtain ⟨X, hX, Y, hY, hne⟩ := (hq _).mp hsingle
  exact hne ((Set.mem_singleton_iff.mp hY).trans (Set.mem_singleton_iff.mp hX).symm)
