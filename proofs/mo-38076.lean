import OMAStatements.S_mo_38076

namespace OMA.P38076

open Polynomial
open scoped Polynomial

/-- Pull back normality of a field extension across a ring isomorphism of base fields. -/
private lemma normal_of_ringEquiv {K K' E : Type*} [Field K] [Field K'] [Field E]
    [Algebra K E] [Algebra K' E] (e : K ≃+* K')
    (he : algebraMap K E = (algebraMap K' E).comp e.toRingHom) [Normal K' E] :
    Normal K E := by
  have hmap : ∀ (q : K'[X]), (q.map e.symm.toRingHom).map (algebraMap K E) =
      q.map (algebraMap K' E) := fun q => by
    rw [Polynomial.map_map, he, RingHom.comp_assoc]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id K' := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, RingHom.comp_id]
  have halg : ∀ x : E, IsIntegral K x := fun x => by
    refine ⟨(minpoly K' x).map e.symm.toRingHom,
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _, ?_⟩
    rw [← eval_map, hmap, eval_map, ← aeval_def, minpoly.aeval]
  have : Algebra.IsIntegral K E := ⟨halg⟩
  have : Algebra.IsAlgebraic K E := inferInstance
  refine ⟨fun x => ?_⟩
  have hdvd : minpoly K x ∣ (minpoly K' x).map e.symm.toRingHom := by
    refine minpoly.dvd K x ?_
    rw [aeval_def, ← eval_map, hmap, eval_map, ← aeval_def, minpoly.aeval]
  have hne : ((minpoly K' x).map e.symm.toRingHom).map (algebraMap K E) ≠ 0 := by
    rw [hmap]
    exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  have hsp : (((minpoly K' x).map e.symm.toRingHom).map (algebraMap K E)).Splits := by
    rw [hmap]; exact Normal.splits (inferInstance : Normal K' E) x
  exact hsp.of_dvd hne (Polynomial.map_dvd (algebraMap K E) hdvd)

/-- Transfer `K'`-algebra automorphisms of `E` to `K`-algebra automorphisms across `e : K ≃+* K'`. -/
private def algEquivOfRingEquiv {K K' E : Type*} [Field K] [Field K'] [Field E]
    [Algebra K E] [Algebra K' E] (e : K ≃+* K')
    (he : algebraMap K E = (algebraMap K' E).comp e.toRingHom) :
    (E ≃ₐ[K'] E) ≃* (E ≃ₐ[K] E) where
  toFun σ :=
    { σ.toRingEquiv with
      commutes' := fun k => by
        change σ (algebraMap K E k) = algebraMap K E k
        rw [he, RingHom.comp_apply, σ.commutes] }
  invFun τ :=
    { τ.toRingEquiv with
      commutes' := fun k' => by
        change τ (algebraMap K' E k') = algebraMap K' E k'
        have hk : algebraMap K' E k' = algebraMap K E (e.symm k') := by
          simp [he]
        rw [hk, τ.commutes] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end OMA.P38076

open Polynomial OMA.P38076 in
open scoped Polynomial Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_38076.main := by
  intro K _ f s₀ f₀ fK hdeg hsep₀
  -- Basic nonvanishing and leading coefficient facts
  have hf₀_ne : f₀ ≠ 0 := hsep₀.ne_zero
  have hf_ne : f ≠ 0 := fun h => hf₀_ne (by simp [f₀, h])
  let ev : K[X] →+* K := Polynomial.evalRingHom s₀
  have hlc₀ : ev f.leadingCoeff ≠ 0 := by
    have hcoeff : f₀.coeff f.natDegree = ev f.leadingCoeff := by
      rw [Polynomial.coeff_map]; rfl
    rw [← hcoeff, ← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf₀_ne
  have hinjAF : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlcF_ne : algebraMap K[X] (RatFunc K) f.leadingCoeff ≠ 0 :=
    fun h => hlc_ne (hinjAF (by simpa using h))
  have hfK_ne : fK ≠ 0 := fun h => hf_ne (Polynomial.map_injective _ hinjAF (by simpa [fK] using h))
  -- Tower A = K[X] → F = RatFunc K → L = fK.SplittingField, with B = integralClosure A L
  let L := fK.SplittingField
  let B := integralClosure K[X] L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
  have hinjAL : Function.Injective (algebraMap K[X] L) := by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) L]
    exact (algebraMap (RatFunc K) L).injective.comp hinjAF
  have hinjAB : Function.Injective (algebraMap K[X] B) := fun x y h =>
    hinjAL (by simpa [← IsScalarTower.algebraMap_apply K[X] B L] using congrArg Subtype.val h)
  have : FaithfulSMul K[X] B := (faithfulSMul_iff_algebraMap_injective K[X] B).mpr hinjAB
  -- Maximal ideal p = ker(ev) of K[X] and a maximal ideal P of B lying over p
  have hev_surj : Function.Surjective ev := fun k => ⟨Polynomial.C k, Polynomial.eval_C⟩
  let p : Ideal K[X] := RingHom.ker ev
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  obtain ⟨P, hP_max, hP_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) p
    (fun x hx => by
      simp only [RingHom.mem_ker] at hx
      rw [hinjAB (hx.trans (map_zero _).symm)]
      exact p.zero_mem)
  have : P.IsMaximal := hP_max
  have : P.LiesOver p := ⟨hP_over.symm⟩
  -- Residue fields A/p ≃+* K and B/P
  let _ : Field (K[X] ⧸ p) := Ideal.Quotient.field p
  let _ : Field (B ⧸ P) := Ideal.Quotient.field P
  let _ : Algebra (K[X] ⧸ p) (B ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap hP_over.symm.le
  let eK : K ≃+* (K[X] ⧸ p) := (RingHom.quotientKerEquivOfSurjective hev_surj).symm
  let _ : Algebra K (B ⧸ P) := ((algebraMap (K[X] ⧸ p) (B ⧸ P)).comp eK.toRingHom).toAlgebra
  have hcomp_AB : (Ideal.Quotient.mk P).comp (algebraMap K[X] B) =
      (algebraMap K (B ⧸ P)).comp ev := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    have h1 : Ideal.Quotient.mk P (algebraMap K[X] B a) =
        algebraMap (K[X] ⧸ p) (B ⧸ P) (Ideal.Quotient.mk p a) := rfl
    have h2 : Ideal.Quotient.mk p a = eK (ev a) := by
      have := RingHom.quotientKerEquivOfSurjective_apply_mk hev_surj a
      exact (eK.apply_symm_apply _).symm.trans (congrArg eK this)
    rw [h1, h2]
    rfl
  -- Integral normalization g of f in K[X][X]
  let g : K[X][X] := f.integralNormalization
  have hg_monic : g.Monic := Polynomial.monic_integralNormalization hf_ne
  let c : K[X] := f.leadingCoeff
  let cL : L := algebraMap K[X] L c
  have hcL_ne : cL ≠ 0 := fun h => hlc_ne (hinjAL (by simpa [cL] using h))
  let fL : L[X] := fK.map (algebraMap (RatFunc K) L)
  have hfL_eq : fL = f.map (algebraMap K[X] L) := by
    simp only [fL, fK, Polynomial.map_map]; rfl
  have hfL_lc : fL.leadingCoeff = cL := by
    rw [hfL_eq]; exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hcL_ne
  let gL : L[X] := g.map (algebraMap K[X] L)
  have hgL_eq : gL = fL.integralNormalization := by
    rw [hfL_eq]; exact (Polynomial.integralNormalization_map _ f hcL_ne).symm
  have hgL_mul : gL * Polynomial.C cL = fL.scaleRoots cL := by
    rw [hgL_eq, ← hfL_lc]; exact Polynomial.integralNormalization_mul_C_leadingCoeff fL
  have hfL_splits : fL.Splits := Polynomial.SplittingField.splits fK
  have hgL_splits : gL.Splits := by
    have hsc : (fL.scaleRoots cL).Splits := hfL_splits.scaleRoots cL
    rw [← hgL_mul] at hsc
    exact hsc.of_dvd (mul_ne_zero (hg_monic.map _).ne_zero (Polynomial.C_ne_zero.mpr hcL_ne))
      (dvd_mul_right _ _)
  have hgL_roots : gL.roots = fL.roots.map (cL * ·) := by
    have hmul := congrArg Polynomial.roots hgL_mul
    rw [Polynomial.roots_mul (mul_ne_zero (hg_monic.map _).ne_zero (Polynomial.C_ne_zero.mpr hcL_ne)),
      Polynomial.roots_C, add_zero, Polynomial.roots_scaleRoots fL (IsUnit.mk0 cL hcL_ne)] at hmul
    exact hmul
  -- Lift roots of gL to B = integralClosure K[X] L
  have hroot_mem : ∀ y ∈ gL.roots, y ∈ B := fun y hy => by
    refine ⟨g, hg_monic, ?_⟩
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hy
  let rb : Multiset B := gL.roots.pmap (fun y hy => (⟨y, hroot_mem y hy⟩ : B)) (fun _ hy => hy)
  have hrb_map : rb.map (algebraMap B L) = gL.roots := by
    change rb.map Subtype.val = gL.roots
    simp [rb, Multiset.map_pmap, Multiset.pmap_eq_map]
  -- Factor g in B[X], then reduce mod P to (B/P)[X]
  have hgB_eq : g.map (algebraMap K[X] B) = (rb.map fun b => X - Polynomial.C b).prod := by
    apply Polynomial.map_injective (algebraMap B L) Subtype.val_injective
    rw [Polynomial.map_map]
    have hcomp : (algebraMap B L).comp (algebraMap K[X] B) = algebraMap K[X] L :=
      IsScalarTower.algebraMap_eq K[X] B L
    rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map]
    have hprod : (rb.map (Polynomial.map (algebraMap B L) ∘ fun b => X - Polynomial.C b)).prod =
        (gL.roots.map fun y => X - Polynomial.C y).prod := by
      rw [← hrb_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun b _ => ?_
      simp
    rw [hprod]
    exact hgL_splits.eq_prod_roots_of_monic (hg_monic.map _)
  let qB : B →+* (B ⧸ P) := Ideal.Quotient.mk P
  let f₀E : (B ⧸ P)[X] := f₀.map (algebraMap K (B ⧸ P))
  let c₀ : K := ev c
  let c₀E : B ⧸ P := algebraMap K (B ⧸ P) c₀
  have hc₀E_ne : c₀E ≠ 0 := (map_ne_zero (algebraMap K (B ⧸ P))).mpr hlc₀
  let g₀E : (B ⧸ P)[X] := f₀E.integralNormalization
  have hg₀E_eq : g₀E = (rb.map fun b => X - Polynomial.C (qB b)).prod := by
    have hmap := congrArg (Polynomial.map qB) hgB_eq
    rw [Polynomial.map_map, hcomp_AB, ← Polynomial.map_map,
      Polynomial.map_multiset_prod, Multiset.map_map] at hmap
    have hg0 : g.map ev = f₀.integralNormalization :=
      (Polynomial.integralNormalization_map ev f hlc₀).symm
    have hg0' : (g.map ev).map (algebraMap K (B ⧸ P)) = g₀E := by
      rw [hg0]
      have hf₀_lc : f₀.leadingCoeff = c₀ :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ev hlc₀
      have hlcE : algebraMap K (B ⧸ P) f₀.leadingCoeff ≠ 0 := by
        rw [hf₀_lc]; exact hc₀E_ne
      exact (Polynomial.integralNormalization_map (algebraMap K (B ⧸ P)) f₀ hlcE).symm
    rw [hg0'] at hmap
    rw [hmap]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp
  have hf₀E_lc : f₀E.leadingCoeff = c₀E := by
    have hf₀_lc : f₀.leadingCoeff = c₀ :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ev hlc₀
    change f₀E.leadingCoeff = algebraMap K (B ⧸ P) c₀
    rw [← hf₀_lc]
    exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _
      (by rw [hf₀_lc]; exact hc₀E_ne)
  have hg₀E_mul : g₀E * Polynomial.C c₀E = f₀E.scaleRoots c₀E := by
    rw [← hf₀E_lc]; exact Polynomial.integralNormalization_mul_C_leadingCoeff f₀E
  have hg₀E_roots : g₀E.roots = rb.map qB := by
    rw [hg₀E_eq]
    have : (rb.map fun b => X - Polynomial.C (qB b)) = (rb.map qB).map fun u => X - Polynomial.C u := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have hf₀E_splits : f₀E.Splits := by
    have hg₀_sp : g₀E.Splits := by
      rw [hg₀E_eq]
      exact Polynomial.Splits.multisetProd fun q hq => by
        rcases Multiset.mem_map.mp hq with ⟨b, _, rfl⟩
        exact Polynomial.Splits.X_sub_C _
    have hsc_sp : (f₀E.scaleRoots c₀E).Splits := by
      rw [← hg₀E_mul]; exact hg₀_sp.mul (Polynomial.Splits.C _)
    have hback := hsc_sp.scaleRoots c₀E⁻¹
    rwa [← Polynomial.scaleRoots_mul, mul_inv_cancel₀ hc₀E_ne, Polynomial.scaleRoots_one] at hback
  have hg₀E_roots_scale : g₀E.roots = f₀E.roots.map (c₀E * ·) := by
    have hg₀E_ne : g₀E ≠ 0 := by
      rw [hg₀E_eq]
      exact (Polynomial.monic_multiset_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _).ne_zero
    have hmul := congrArg Polynomial.roots hg₀E_mul
    rw [Polynomial.roots_mul (mul_ne_zero hg₀E_ne (Polynomial.C_ne_zero.mpr hc₀E_ne)),
      Polynomial.roots_C, add_zero, Polynomial.roots_scaleRoots f₀E (IsUnit.mk0 c₀E hc₀E_ne)] at hmul
    exact hmul
  -- Separability of f₀ implies (rb.map qB).Nodup, hence fK.Separable and IsGalois (RatFunc K) L
  have hnodup_qB : (rb.map qB).Nodup := by
    rw [← hg₀E_roots, hg₀E_roots_scale]
    exact (Polynomial.nodup_roots hsep₀.map).map (mul_right_injective₀ hc₀E_ne)
  have hfK_sep : fK.Separable := by
    have hnodup_rb : rb.Nodup := Multiset.Nodup.of_map qB hnodup_qB
    have hnodup_gL : gL.roots.Nodup := by
      rw [← hrb_map]; exact hnodup_rb.map Subtype.val_injective
    have hnodup_fL : fL.roots.Nodup := by
      rw [hgL_roots] at hnodup_gL; exact Multiset.Nodup.of_map (cL * ·) hnodup_gL
    have hfL_sep : fL.Separable :=
      (Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero hfK_ne) hfL_splits).mp hnodup_fL
    exact (Polynomial.separable_map (algebraMap (RatFunc K) L)).mp hfL_sep
  have : IsGalois (RatFunc K) L := IsGalois.of_separable_splitting_field hfK_sep
  -- Galois action of G = fK.Gal on B and surjectivity onto Gal((B/P)/(A/p)) ≃ Gal((B/P)/K) → f₀.Gal
  let _ : MulSemiringAction fK.Gal B := IsIntegralClosure.MulSemiringAction K[X] (RatFunc K) L B
  have : SMulCommClass fK.Gal K[X] B := ⟨fun σ a b => by
    change galRestrict K[X] (RatFunc K) L B σ (a • b) = a • galRestrict K[X] (RatFunc K) L B σ b
    exact map_smul _ a b⟩
  have : Algebra.IsInvariant K[X] B fK.Gal :=
    Algebra.isInvariant_of_isGalois K[X] (RatFunc K) L B
  have : Normal (K[X] ⧸ p) (B ⧸ P) := Ideal.Quotient.normal fK.Gal p P
  have : Normal K (B ⧸ P) := normal_of_ringEquiv eK rfl
  have : Fact (f₀.map (algebraMap K (B ⧸ P))).Splits := ⟨hf₀E_splits⟩
  let ψ : MulAction.stabilizer fK.Gal P →* ((B ⧸ P) ≃ₐ[K[X] ⧸ p] (B ⧸ P)) :=
    Ideal.Quotient.stabilizerHom P p fK.Gal
  let toK : ((B ⧸ P) ≃ₐ[K[X] ⧸ p] (B ⧸ P)) ≃* ((B ⧸ P) ≃ₐ[K] (B ⧸ P)) :=
    algEquivOfRingEquiv eK rfl
  let ρ : ((B ⧸ P) ≃ₐ[K] (B ⧸ P)) →* f₀.Gal := Polynomial.Gal.restrict f₀ (B ⧸ P)
  let Φ : MulAction.stabilizer fK.Gal P →* f₀.Gal := ρ.comp (toK.toMonoidHom.comp ψ)
  have hΦ_surj : Function.Surjective Φ :=
    (Polynomial.Gal.restrict_surjective f₀ (B ⧸ P)).comp
      (toK.surjective.comp (Ideal.Quotient.stabilizerHom_surjective fK.Gal p P))
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    apply Subtype.ext
    apply Polynomial.Gal.ext
    intro r hr
    have hr_roots : r ∈ fL.roots := by
      rw [Polynomial.mem_rootSet] at hr
      exact (Polynomial.mem_roots (Polynomial.map_ne_zero hfK_ne)).mpr
        (by simpa [fL, Polynomial.aeval_def, Polynomial.eval_map] using hr.2)
    have hcr_roots : cL * r ∈ gL.roots := by
      rw [hgL_roots]; exact Multiset.mem_map_of_mem _ hr_roots
    rw [← hrb_map] at hcr_roots
    rcases Multiset.mem_map.mp hcr_roots with ⟨b, hb_mem, hb_val⟩
    let σG : Gal(L/RatFunc K) := σ.1
    have hσb_val : ((σ.1 • b : B) : L) = cL * σ.1 r := by
      change algebraMap B L (galRestrict K[X] (RatFunc K) L B σG b) = cL * σG r
      rw [algebraMap_galRestrict_apply K[X] σG b, hb_val, map_mul]
      have hcL_fix : σG cL = cL := σG.commutes (algebraMap K[X] (RatFunc K) c)
      rw [hcL_fix]
    have hσb_mem : σ.1 • b ∈ rb := by
      have hσr_roots : σ.1 r ∈ fL.roots := by
        refine (Polynomial.mem_roots (Polynomial.map_ne_zero hfK_ne)).mpr ?_
        change Polynomial.eval (σG r) fL = 0
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algEquiv,
          AlgHom.comp_apply, (Polynomial.mem_rootSet.mp hr).2, map_zero]
      have hmemL : ((σ.1 • b : B) : L) ∈ gL.roots := by
        rw [hσb_val, hgL_roots]; exact Multiset.mem_map_of_mem _ hσr_roots
      rw [← hrb_map] at hmemL
      rcases Multiset.mem_map.mp hmemL with ⟨b', hb'_mem, hb'_val⟩
      exact Subtype.ext hb'_val ▸ hb'_mem
    have hq_mem : qB b ∈ f₀E.roots.map (c₀E * ·) := by
      rw [← hg₀E_roots_scale, hg₀E_roots]; exact Multiset.mem_map_of_mem qB hb_mem
    rcases Multiset.mem_map.mp hq_mem with ⟨u, hu_roots, hu_eq⟩
    have hu_rootSet : u ∈ f₀.rootSet (B ⧸ P) := by
      simpa [Polynomial.rootSet, f₀E] using hu_roots
    have hfix_u : (toK (ψ σ)) u = u := by
      have hsmul := Polynomial.Gal.restrict_smul (p := f₀) (E := B ⧸ P) (toK (ψ σ)) ⟨u, hu_rootSet⟩
      change ↑(Φ σ • (⟨u, hu_rootSet⟩ : f₀.rootSet (B ⧸ P))) = (toK (ψ σ)) u at hsmul
      rw [hσ, one_smul] at hsmul
      exact hsmul.symm
    have hq_eq : qB (σ.1 • b) = qB b := by
      have h1 : qB (σ.1 • b) = (toK (ψ σ)) (qB b) := by
        change Ideal.Quotient.mk P (σ.1 • b) = ψ σ (Ideal.Quotient.mk P b)
        exact (Ideal.Quotient.stabilizerHom_apply P p fK.Gal σ b).symm
      rw [h1, ← hu_eq, map_mul, (toK (ψ σ)).commutes c₀, hfix_u]
    have hbe : σ.1 • b = b := Multiset.inj_on_of_nodup_map hnodup_qB (σ.1 • b) hσb_mem b hb_mem hq_eq
    have hval_eq : cL * σ.1 r = cL * r := by
      rw [← hσb_val, hbe]; exact hb_val
    exact mul_left_cancel₀ hcL_ne hval_eq
  let eΦ : MulAction.stabilizer fK.Gal P ≃* f₀.Gal := MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  exact ⟨(MulAction.stabilizer fK.Gal P).subtype.comp eΦ.symm.toMonoidHom,
    Subtype.val_injective.comp eΦ.symm.injective⟩
