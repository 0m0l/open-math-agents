import OMAStatements.S_mo_177644

namespace OMA.Mo177644Helper

open OMA.S_mo_177644

private lemma twistPoly_cancel {k : Type*} [Field k] (m : Nat) (τ : k ≃+* k)
    (f : MvPolynomial (Fin m) k) :
    twistPoly m τ (twistPoly m τ.symm f) = f := by
  simp [twistPoly, MvPolynomial.map_map, MvPolynomial.map_id]

private lemma isHomogeneous_twistPoly {k : Type*} [Field k] {m : Nat} (τ : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (d : Nat) :
    f.IsHomogeneous d ↔ (twistPoly m τ f).IsHomogeneous d := by
  constructor
  · intro hf u hu
    rw [twistPoly, MvPolynomial.coeff_map] at hu
    exact hf (fun h => hu (by simp [h]))
  · intro hf u hu
    apply hf
    rw [twistPoly, MvPolynomial.coeff_map]
    exact mt τ.map_eq_zero_iff.mp hu

private lemma eval_twistPoly {k : Type*} [Field k] {m : Nat} (τ : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    τ (MvPolynomial.eval P (twistPoly m τ.symm f)) = MvPolynomial.eval (τ ∘ P) f := by
  change (τ : k →+* k) (MvPolynomial.eval P (twistPoly m τ.symm f)) = _
  rw [MvPolynomial.map_eval]
  change MvPolynomial.eval (τ ∘ P) (twistPoly m τ (twistPoly m τ.symm f)) = _
  rw [twistPoly_cancel]

private lemma comap_pointIdeal {k : Type*} [Field k] {m : Nat} (τ : k ≃+* k)
    (P : Fin m → k) :
    Ideal.comap (twistPoly m τ.symm) (pointIdeal P) = pointIdeal (τ ∘ P) := by
  ext f
  simp only [Ideal.mem_comap, pointIdeal, RingHom.mem_ker]
  rw [← τ.map_eq_zero_iff, eval_twistPoly]

private lemma comap_span_twistPoly {k : Type*} [Field k] {m : Nat} (τ : k ≃+* k)
    {idx : Type*} (F : idx → MvPolynomial (Fin m) k) :
    Ideal.comap (twistPoly m τ)
      (Ideal.span (Set.range (fun j => twistPoly m τ (F j)))) =
      Ideal.span (Set.range F) := by
  have hcancel (f : MvPolynomial (Fin m) k) :
      twistPoly m τ.symm (twistPoly m τ f) = f :=
    twistPoly_cancel m τ.symm f
  apply le_antisymm
  · intro f hf
    have hmem : twistPoly m τ.symm (twistPoly m τ f) ∈
        Ideal.map (twistPoly m τ.symm)
          (Ideal.span (Set.range (fun j => twistPoly m τ (F j)))) :=
      Ideal.mem_map_of_mem _ hf
    rw [Ideal.map_span, hcancel] at hmem
    have himg : (twistPoly m τ.symm) '' Set.range (fun j => twistPoly m τ (F j)) =
        Set.range F := by
      ext g
      simp [hcancel]
    rwa [himg] at hmem
  · intro f hf
    rw [Ideal.mem_comap]
    have hmem : twistPoly m τ f ∈
        Ideal.map (twistPoly m τ) (Ideal.span (Set.range F)) :=
      Ideal.mem_map_of_mem _ hf
    rw [Ideal.map_span] at hmem
    have himg : (twistPoly m τ) '' Set.range F =
        Set.range (fun j => twistPoly m τ (F j)) := by
      ext g
      simp
    rwa [himg] at hmem

end OMA.Mo177644Helper

open OMA.S_mo_177644 OMA.Mo177644Helper in
theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ sigma m
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f
    exact ⟨twistPoly_cancel m sigma f, twistPoly_cancel m sigma.symm f⟩
  · intro c
    simp [twistPoly, MvPolynomial.map_C]
  · intro i
    simp [twistPoly, MvPolynomial.map_X]
  · intro f d
    exact isHomogeneous_twistPoly sigma.symm f d
  · intro f P
    exact eval_twistPoly sigma f P
  · intro idx F P
    simp only [zeroLocus, Set.mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    rw [← eval_twistPoly sigma (F j) P, sigma.map_eq_zero_iff]
  · intro P
    simp only [Function.comp_apply, ne_eq, sigma.map_eq_zero_iff]
  · intro P Q
    constructor
    · rintro ⟨lam, hlam, h⟩
      refine ⟨sigma lam, by simpa using hlam, fun i => ?_⟩
      simp [h i, map_mul]
    · rintro ⟨lam, hlam, h⟩
      refine ⟨sigma.symm lam, by simpa using hlam, fun i => ?_⟩
      have hi := congrArg sigma.symm (h i)
      simpa [map_mul] using hi
  · intro P
    exact comap_pointIdeal sigma P
  · intro P i
    simp [twistPoly, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
  · intro idx F
    exact comap_span_twistPoly sigma.symm F
  · intro P
    exact comap_pointIdeal sigma.symm P
