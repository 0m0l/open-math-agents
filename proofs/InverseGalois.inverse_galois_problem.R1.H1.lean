import OMAReductions.R_InverseGalois_inverse_galois_problem_R1
import Mathlib

/-! A trivial group is realized by `ℚ` itself. A nontrivial finite group `G` embeds into
`Equiv.Perm (Fin (card G))` by Cayley's theorem (left multiplication transported along
`Fintype.equivFin`); its image is a nontrivial subgroup, and the separable polynomial given by
the hypothesis has a Galois splitting field whose Galois group is isomorphic to `G`. -/

theorem IGR1H1.realize {F : Type} [Field F] (f : Polynomial F) (hf : f.Separable) {G : Type} [Group G]
    (i : G ≃* f.Gal) : InverseGalois.IsRealizable F G := by
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hf
  exact ⟨⟨{ L := f.SplittingField
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := this
            iso := i }⟩⟩

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro h G _ _
  rcases subsingleton_or_nontrivial G with hG | hG
  · haveI : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) := ⟨fun a b => AlgEquiv.ext fun x => by
      have h1 := a.commutes x
      have h2 := b.commutes x
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
      rw [h1, h2]⟩
    exact ⟨⟨{ L := ℚ
              to_field := inferInstance
              to_algebra := inferInstance
              to_isGalois := inferInstance
              iso := { toFun := fun _ => 1
                       invFun := fun _ => 1
                       left_inv := fun _ => Subsingleton.elim _ _
                       right_inv := fun _ => Subsingleton.elim _ _
                       map_mul' := fun _ _ => Subsingleton.elim _ _ } }⟩⟩
  · let e := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
      { toFun := fun g => (e.symm.trans (MulAction.toPerm g)).trans e
        map_one' := by ext x; simp
        map_mul' := by intro a b; ext x; simp [mul_smul, mul_assoc] }
    have hinj : Function.Injective φ := by
      intro a b hab
      have := congrArg (fun σ : Equiv.Perm (Fin (Fintype.card G)) => e.symm (σ (e 1))) hab
      simpa [φ] using this
    have hn : 2 ≤ Fintype.card G := Fintype.one_lt_card
    have : Nontrivial φ.range := Function.Injective.nontrivial (MonoidHom.ofInjective hinj).injective
    obtain ⟨f, hf, ⟨i⟩⟩ := h _ φ.range hn inferInstance
    exact IGR1H1.realize f hf ((MonoidHom.ofInjective hinj).trans i)
