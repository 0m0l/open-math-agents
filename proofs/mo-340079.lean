import OMAStatements.S_mo_340079
import Mathlib

open CategoryTheory AlgebraicGeometry Limits

theorem OMA.solution : type_of% @OMA.S_mo_340079.main := by
  refine ⟨fun S => ⟨inferInstance, fun X => ?_, fun J hJ => ?_⟩, ?_⟩
  · exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  · have hs : ∀ (X : Over S), Presieve.IsSheaf J (yoneda.obj X) := fun X =>
      Presieve.isSheaf_of_le _ hJ (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    exact ⟨GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj J hs, hs⟩
  · intro S
    have ht : ¬ (⊤ : GrothendieckTopology (Over S)).Subcanonical := by
      intro h
      have hs : Presieve.IsSheaf (⊤ : GrothendieckTopology (Over S))
          (yoneda.obj (Over.mk (Scheme.emptyTo S))) :=
        GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
      have := hs (X := Over.mk (𝟙 S)) ⊥ (by trivial)
      obtain ⟨t, -, -⟩ := this (fun _ _ hf => hf.elim) (fun _ _ _ _ _ _ _ h1 _ _ => h1.elim)
      have f : S ⟶ ∅ := t.left
      have p : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
      exact isEmptyElim (α := (∅ : Scheme)) (f.base p)
    refine ⟨?_, ?_, ht⟩
    · rw [bot_lt_iff_ne_bot]
      intro h
      have hm : (⊥ : Sieve (Over.mk (Scheme.emptyTo S))) ∈
          Scheme.zariskiTopology.over S (Over.mk (Scheme.emptyTo S)) := by
        rw [GrothendieckTopology.mem_over_iff]
        have e : Sieve.overEquiv (Over.mk (Scheme.emptyTo S)) ⊥ = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro Z f hf
          rw [Sieve.overEquiv_iff] at hf
          exact hf.elim
        rw [e]
        have : IsEmpty (Over.mk (Scheme.emptyTo S)).left := inferInstanceAs (IsEmpty (∅ : Scheme))
        exact Scheme.bot_mem_grothendieckTopology _
      rw [h, GrothendieckTopology.bot_covering] at hm
      have : (⊥ : Sieve (Over.mk (Scheme.emptyTo S))).arrows (𝟙 _) := by
        rw [hm]; trivial
      exact this
    · rw [lt_top_iff_ne_top]
      intro h
      apply ht
      rw [← h]
      infer_instance
