import OMAStatements.S_mo_349727
/- References:
aceituna and HJRW, Can a non-compact manifold become compact by cutting it?, 2020, https://mathoverflow.net/questions/349727
-/

open OMA.S_mo_349727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349727.main) := by
  rintro ⟨n, V, tV, cV, S, tS, cS, τ, hV, _, hτ, _, hcut⟩
  let forget : CutPre τ → V := Sum.elim Subtype.val
    (Sum.elim (fun p => τ (p.1, p.2.val)) (fun p => τ (p.1, p.2.val)))
  have hcont : Continuous forget :=
    continuous_subtype_val.sumElim
      ((hτ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sumElim
       (hτ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  have respects : ∀ a b, CutRel τ a b → forget a = forget b := by
    rintro (a | (⟨s, t⟩ | ⟨s, t⟩)) (b | (⟨s', t'⟩ | ⟨s', t'⟩)) h <;>
      first | exact h.symm | exact False.elim h
  let reglue : CutSpace τ → V := Quot.lift forget respects
  have onto : Function.Surjective reglue := by
    intro v
    by_cases hv : v ∈ hypersurface τ
    · obtain ⟨s, rfl⟩ := hv
      exact ⟨Quot.mk _ (.inr (.inl (s, ⟨0, (le_refl (0 : ℝ))⟩))), rfl⟩
    · exact ⟨Quot.mk _ (.inl ⟨v, hv⟩), rfl⟩
  exact hV.2.2.2 (Function.Surjective.compactSpace (continuous_quot_lift respects hcont) onto)
