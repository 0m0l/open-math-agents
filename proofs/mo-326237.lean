import OMAStatements.S_mo_326237
import Mathlib

open Polynomial

namespace Mo326237

theorem germ_alg_closed {I : Type} (U : Ultrafilter I) (F : Type) [Field F] [IsAlgClosed F] :
    IsAlgClosed ((U : Filter I).Germ F) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hirr
  let Φ : (I → F) →+* (U : Filter I).Germ F := Filter.Germ.coeRingHom (U : Filter I)
  have hΦ : Function.Surjective Φ := fun g => by
    induction g using Filter.Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  have hl : p ∈ Polynomial.lifts Φ := by
    rw [Polynomial.lifts_iff_set_range]
    obtain ⟨q, hq⟩ := Polynomial.map_surjective Φ hΦ p
    exact ⟨q, hq⟩
  obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hn : 0 < p.natDegree := hirr.natDegree_pos
  have hroot : ∀ i : I, ∃ x : F, (q.map (Pi.evalRingHom (fun _ : I => F) i)).IsRoot x := by
    intro i
    apply IsAlgClosed.exists_root
    have hmon : (q.map (Pi.evalRingHom (fun _ : I => F) i)).Monic := hqm.map _
    have : (q.map (Pi.evalRingHom (fun _ : I => F) i)).natDegree = q.natDegree :=
      hqm.natDegree_map _
    intro h0
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero] at h0
    have : (q.map (Pi.evalRingHom (fun _ : I => F) i)).natDegree = 0 := by exact_mod_cast h0
    omega
  choose xf hxf using hroot
  refine ⟨Φ xf, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have : Polynomial.eval xf q = 0 := by
    funext i
    have h1 := hxf i
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h1
    have h2 := Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ : I => F) i) xf (p := q)
    simpa [h1] using h2.symm
  rw [this, map_zero]

theorem not_square {σ : Type} (t : σ) (a b : MvPolynomial σ ℂ) (hb : b ≠ 0)
    (h : a ^ 2 = MvPolynomial.X t * b ^ 2) : False := by
  have hX : (MvPolynomial.X t : MvPolynomial σ ℂ) ≠ 0 := MvPolynomial.X_ne_zero t
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have ha : a ≠ 0 := by
    rintro rfl
    apply mul_ne_zero hX hb2
    simpa using h.symm
  have e1 := congrArg (MvPolynomial.degreeOf t) h
  rw [MvPolynomial.degreeOf_mul_eq hX hb2, pow_two, MvPolynomial.degreeOf_mul_eq ha ha,
    pow_two, MvPolynomial.degreeOf_mul_eq hb hb] at e1
  simp at e1
  omega

end Mo326237

open Mo326237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro h
  have h1 := h ℂ ℕ (Filter.hyperfilter ℕ)
  obtain ⟨s, hs, htop⟩ := h1
  let U := Filter.hyperfilter ℕ
  let K := (U : Filter ℕ).Germ ℂ
  letI : Algebra ℂ K := (OMA.S_mo_326237.diag ℂ U).toAlgebra
  have hcl : IsAlgClosed K := germ_alg_closed U ℂ
  rcases s.eq_empty_or_nonempty with hse | ⟨t, ht⟩
  · subst hse
    rw [IntermediateField.adjoin_empty] at htop
    have hmem : ((fun n : ℕ => (n : ℂ) : ℕ → ℂ) : K) ∈ (⊥ : IntermediateField ℂ K) := by
      rw [htop]; trivial
    rw [IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc' : (fun _ : ℕ => c) =ᶠ[(U : Filter ℕ)] (fun n : ℕ => (n : ℂ)) := by
      apply Filter.Germ.coe_eq.mp
      exact hc
    have hsub : {n : ℕ | c = (n : ℂ)}.Subsingleton := by
      intro a ha b hb
      have : (a : ℂ) = b := ha.symm.trans hb
      exact_mod_cast this
    have hfin := hsub.finite
    have h2 : {n : ℕ | c = (n : ℂ)} ∈ (U : Filter ℕ) := hc'
    have h3 : {n : ℕ | c = (n : ℂ)}ᶜ ∈ (U : Filter ℕ) :=
      Filter.hyperfilter_le_cofinite hfin.compl_mem_cofinite
    exact (Filter.empty_notMem (U : Filter ℕ)) (by simpa using Filter.inter_mem h2 h3)
  · have e2 : ↥(IntermediateField.adjoin ℂ (Set.range (Subtype.val : s → K))) ≃ₐ[ℂ] K :=
      (IntermediateField.equivOfEq (by rw [Subtype.range_coe]; exact htop)).trans
        IntermediateField.topEquiv
    let e := hs.aevalEquivField.trans e2
    have hR : IsAlgClosed (FractionRing (MvPolynomial s ℂ)) :=
      IsAlgClosed.of_ringEquiv K _ e.symm.toRingEquiv
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (MvPolynomial s ℂ) (FractionRing (MvPolynomial s ℂ))
        (MvPolynomial.X ⟨t, ht⟩)) (by norm_num : 0 < 2)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial s ℂ) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb1 : algebraMap (MvPolynomial s ℂ) (FractionRing (MvPolynomial s ℂ)) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    have hr2 : algebraMap (MvPolynomial s ℂ) (FractionRing (MvPolynomial s ℂ)) (a ^ 2) =
        algebraMap (MvPolynomial s ℂ) (FractionRing (MvPolynomial s ℂ))
          (MvPolynomial.X ⟨t, ht⟩ * b ^ 2) := by
      rw [map_pow, map_mul, map_pow]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hb1)] at hr
      exact hr
    exact not_square (⟨t, ht⟩ : s) a b hb0 (IsFractionRing.injective _ _ hr2)
