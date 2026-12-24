import OMAStatements.S_mo_340079
import Mathlib

open CategoryTheory AlgebraicGeometry

private lemma not_subcanonical_top_over_spec_int :
    let S : Scheme.{0} := Spec (CommRingCat.of ℤ)
    ¬ (⊤ : GrothendieckTopology (Over S)).Subcanonical := by
  intro S htop
  have : (⊤ : GrothendieckTopology (Over S)).Subcanonical := htop
  let X : Over S := Over.mk (𝟙 S)
  let Y : Over S := Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (ℤ × ℤ))))
  have hbot : (⊥ : Sieve X) ∈ (⊤ : GrothendieckTopology (Over S)) X := trivial
  have hsh : Presieve.IsSheafFor (yoneda.obj Y) (⊥ : Sieve X).arrows :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) _ hbot
  let f1 : X ⟶ Y := Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))) (by
    dsimp [X, Y]
    rw [← Spec.map_comp]
    have : (RingHom.fst ℤ ℤ).comp (Int.castRingHom (ℤ × ℤ)) = RingHom.id ℤ := by
      ext x; simp
    change Spec.map (CommRingCat.ofHom ((RingHom.fst ℤ ℤ).comp (Int.castRingHom (ℤ × ℤ)))) = 𝟙 S
    rw [this]; exact Spec.map_id _)
  let f2 : X ⟶ Y := Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ))) (by
    dsimp [X, Y]
    rw [← Spec.map_comp]
    have : (RingHom.snd ℤ ℤ).comp (Int.castRingHom (ℤ × ℤ)) = RingHom.id ℤ := by
      ext x; simp
    change Spec.map (CommRingCat.ofHom ((RingHom.snd ℤ ℤ).comp (Int.castRingHom (ℤ × ℤ)))) = 𝟙 S
    rw [this]; exact Spec.map_id _)
  have heq : f1 = f2 := hsh.isSeparatedFor.ext (fun _ _ h => False.elim h)
  have hspec : Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ)) =
      Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ)) := congrArg CommaMorphism.left heq
  have hring : CommRingCat.ofHom (RingHom.fst ℤ ℤ) = CommRingCat.ofHom (RingHom.snd ℤ ℤ) :=
    congrArg Opposite.unop (Spec.fullyFaithful.map_injective hspec)
  have h10 : (1 : ℤ) = 0 := congrArg (fun g : CommRingCat.of (ℤ × ℤ) ⟶ CommRingCat.of ℤ =>
    g.hom (1, 0)) hring
  exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_340079.main := by
  refine ⟨fun S => ?_, ?_⟩
  · refine ⟨inferInstance, fun X => ?_, fun J hJ => ?_⟩
    · exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X)
    · have hsub : J.Subcanonical := by
        apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
        intro X
        exact Presieve.isSheaf_of_le (yoneda.obj X) hJ
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X))
      exact ⟨hsub, fun X =>
        Presieve.isSheaf_of_le (yoneda.obj X) hJ
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X))⟩
  · dsimp only
    let S : Scheme.{0} := Spec (CommRingCat.of ℤ)
    have hnot : ¬ (⊤ : GrothendieckTopology (Over S)).Subcanonical :=
      not_subcanonical_top_over_spec_int
    refine ⟨?_, ?_, hnot⟩
    · refine lt_of_le_of_ne bot_le fun h => ?_
      let Z : Over S := Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom PUnit.{1})))
      have hempty : IsEmpty Z.left := by
        refine ⟨fun x => x.isPrime.ne_top ?_⟩
        refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
        have : (1 : PUnit.{1}) = 0 := Subsingleton.elim _ _
        rw [this]; exact x.asIdeal.zero_mem
      have hcov : (⊥ : Sieve Z) ∈ (Scheme.zariskiTopology.over S) Z := by
        rw [GrothendieckTopology.mem_over_iff]
        have : IsEmpty Z.left := hempty
        exact Scheme.zariskiTopology.superset_covering bot_le
          (Scheme.bot_mem_grothendieckTopology (P := @IsOpenImmersion) Z.left)
      have hbot : (⊥ : Sieve Z) ∈ (⊥ : GrothendieckTopology (Over S)) Z := h ▸ hcov
      have htop : (⊥ : Sieve Z) = ⊤ := hbot
      have hmem : (⊥ : Sieve Z).arrows (𝟙 Z) := by
        rw [htop]; trivial
      exact hmem
    · refine lt_of_le_of_ne le_top fun h => hnot (h ▸ inferInstance)
