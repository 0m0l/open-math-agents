import OMAStatements.S_mo_458697

open CategoryTheory Opposite Cardinal

namespace OMA.P458697
open OMA.S_mo_458697

lemma card_le (B : CommRingCat.{0}) (h : Algebra.FinitePresentation ℤ B) : #B ≤ ℵ₀ := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := B)).1
    (by have := h; infer_instance : Algebra.FiniteType ℤ B)
  calc #B ≤ #(MvPolynomial (Fin n) ℤ) := Cardinal.mk_le_of_surjective hf
    _ ≤ max (max #ℤ #(Fin n)) ℵ₀ := MvPolynomial.cardinalMk_le_max
    _ = ℵ₀ := by simp

lemma no_hom (B : CommRingCat.{0}) (h : Algebra.FinitePresentation ℤ B) [Nontrivial B]
    (x : ℂ →+* B) : False := by
  have h1 : #ℂ ≤ #B := Cardinal.mk_le_of_injective x.injective
  have h2 := card_le B h
  rw [Cardinal.mk_complex] at h1
  exact absurd (h1.trans h2) (not_le.2 Cardinal.aleph0_lt_continuum)

end OMA.P458697

open OMA.S_mo_458697 OMA.P458697 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  rintro ⟨-, hF⟩
  let K := CommRingCat.of ℂ
  let f : K ⟶ K := CommRingCat.ofHom (RingHom.id ℂ)
  let g : K ⟶ K := CommRingCat.ofHom (starRingEnd ℂ)
  have hfg : F.map f.op = F.map g.op := by
    ext B x
    change f ≫ x = g ≫ x
    have hB2 : Algebra.FinitePresentation ℤ (ι.obj B) := B.2
    rcases subsingleton_or_nontrivial (ι.obj B) with hB | hB
    · ext z; exact Subsingleton.elim _ _
    · exact (no_hom (ι.obj B) hB2 x.hom).elim
  have := congrArg Quiver.Hom.unop (F.map_injective hfg)
  have h2 := congrArg (fun φ : K ⟶ K => φ.hom Complex.I) this
  simp only [f, g, CommRingCat.hom_ofHom, Quiver.Hom.unop_op] at h2
  change Complex.I = (starRingEnd ℂ) Complex.I at h2
  rw [Complex.conj_I] at h2
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3
