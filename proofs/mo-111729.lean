import OMAStatements.S_mo_111729

open OMA.S_mo_111729
namespace Ex111729

lemma transferC {S D : Type*} [CommRing S] [CommRing D] [IsLocalRing D] (e : S ≃+* D)
    (J : Ideal S) [J.IsMaximal] [IsAdicComplete J S] : IsAdicComplete (IsLocalRing.maximalIdeal D) D := by
  have he : (J.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
  rw [← IsLocalRing.eq_maximalIdeal he]
  exact (IsAdicComplete.congr_ringEquiv J e).2 inferInstance

lemma completePS (K : Type*) [Field K] : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 3) K)) (MvPowerSeries (Fin 3) K) := by
  classical
  let P := MvPolynomial (Fin 3) K
  let m := MvPolynomial.idealOfVars (Fin 3) K
  have hm : m = RingHom.ker (MvPolynomial.constantCoeff : P →+* K) := by
    ext p
    change p ∈ MvPolynomial.idealOfVars (Fin 3) K ↔ MvPolynomial.constantCoeff p = 0
    rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) K), MvPolynomial.mem_pow_idealOfVars_iff']
    simp [MvPolynomial.constantCoeff_eq, Finsupp.degree_eq_zero_iff]
  have : m.IsMaximal := by
    rw [hm]
    apply RingHom.ker_isMaximal_of_surjective
    exact fun k => ⟨MvPolynomial.C k, by simp⟩
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) K).toRingEquiv
  let J := m.map (algebraMap P (AdicCompletion m P))
  have : J.IsMaximal := AdicCompletion.isMaximal_map_of_le m m le_rfl (IsNoetherian.noetherian m)
  have : IsAdicComplete J (AdicCompletion m P) := AdicCompletion.isAdicComplete_self m (IsNoetherian.noetherian m)
  exact transferC e.symm J

lemma quotientComplete {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (I : Ideal S) [IsLocalRing (S ⧸ I)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (S ⧸ I)) (S ⧸ I) := by
  let m := IsLocalRing.maximalIdeal S
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalHom f := Function.Surjective.isLocalHom f hf
  have he : m.map f = IsLocalRing.maximalIdeal (S ⧸ I) := by
    change (IsLocalRing.maximalIdeal S).map f = _
    rw [← IsLocalRing.maximalIdeal_comap f, Ideal.map_comap_of_surjective f hf]
  refine { toIsHausdorff := inferInstance, toIsPrecomplete := ?_ }
  rw [← he]
  change IsPrecomplete (m.map (algebraMap S (S ⧸ I))) (S ⧸ I)
  apply IsPrecomplete.map_algebraMap_iff.mpr
  apply AdicCompletion.of_surjective_iff.mp
  intro x
  obtain ⟨y,rfl⟩ := AdicCompletion.map_surjective m (f := I.mkQ) (Submodule.mkQ_surjective I) x
  obtain ⟨z,rfl⟩ := AdicCompletion.of_surjective m S y
  exact ⟨_, (AdicCompletion.map_of ..).symm⟩

noncomputable section

def dn {D : Type*} (a b : D) : DualNumber D := ⟨a,b⟩
def fam {k D : Type*} [Field k] [CommRing D] [Algebra k D] (I : Ideal (DualNumber D)) : AdjoinRoot (Polynomial.X ^ 2 : Polynomial k) →+* (DualNumber D ⧸ I) := (Ideal.Quotient.mk I).comp (dualBaseMap k D)

lemma rootAnn {k : Type*} [Field k] (y : AdjoinRoot (Polynomial.X ^ 2 : Polynomial k))
    (hy : AdjoinRoot.root _ * y = 0) : AdjoinRoot.root _ ∣ y := by
  let X : Polynomial k := Polynomial.X
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
  change AdjoinRoot.mk (X ^ 2) X * AdjoinRoot.mk _ p = 0 at hy
  rw [← map_mul, AdjoinRoot.mk_eq_zero] at hy
  obtain ⟨v,hv⟩ := hy
  rw [pow_two, mul_assoc] at hv
  have hp := mul_left_cancel₀ (show X ≠ 0 from Polynomial.X_ne_zero) hv
  exact ⟨AdjoinRoot.mk _ v, by rw [hp, map_mul]; rfl⟩

lemma flatDiv {K D : Type*} [CommRing K] [CommRing D] (f : K →+* D) (h : f.Flat)
    (e : K) (he : ∀ y, e * y = 0 → e ∣ y) (z : D) (hz : f e * z = 0) : f e ∣ z := by
  letI : Algebra K D := f.toAlgebra
  have : Module.Flat K D := h
  have H : e • z = 0 := hz
  obtain ⟨n,a,y,ha,hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => e) (x := fun _ => z) (by simpa only [Fin.sum_univ_one] using H)
  have hz' : z = ∑ j, a 0 j • y j := ha 0
  rw [hz']
  apply Finset.dvd_sum
  intro j _
  obtain ⟨b,hbj⟩ := he (a 0 j) (by simpa only [Fin.sum_univ_one] using hb j)
  change f e ∣ f (a 0 j) * y j
  rw [hbj, map_mul, mul_assoc]
  exact dvd_mul_right ..

lemma flatNecessary {k D : Type*} [Field k] [CommRing D] [Algebra k D] (a b c : D) (hca : c * a = 0)
    (I : Ideal (DualNumber D)) (hI : I = Ideal.span {dn a b})
    (h : @RingHom.Flat (AdjoinRoot (Polynomial.X ^ 2 : Polynomial k)) (DualNumber D ⧸ I) _ _ (fam (k := k) I)) : a ∣ c * b := by
  let q := Ideal.Quotient.mk I
  let f := fam (k := k) I
  let e := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial k)
  have he : f e = q DualNumber.eps := by simp [f,e,dualBaseMap,fam,q]
  let w := dn (c * b) 0
  have hz : f e * q w = 0 := by
    rw [he, ← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI,Ideal.mem_span_singleton]
    refine ⟨dn c 0, ?_⟩
    apply TrivSqZeroExt.ext
    · change 0 * (c*b) = a*c
      simp [mul_comm a c,hca]
    · change 0 * 0 + 1 * (c*b) = a*0 + b*c
      simp [mul_comm b c]
  obtain ⟨v,hv⟩ := flatDiv (D := DualNumber D ⧸ I) f h e rootAnn (q w) hz
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [he, ← map_mul] at hv
  have H := Ideal.Quotient.eq.mp hv
  rw [hI,Ideal.mem_span_singleton] at H
  obtain ⟨u,hu⟩ := H
  refine ⟨u.fst, ?_⟩
  have H := congrArg TrivSqZeroExt.fst hu
  change c*b - 0 * v.fst = a*u.fst at H
  simpa using H

lemma minorsOne {D : Type*} [CommRing D] (x : D) :
    minorsIdeal 1 (Matrix.of fun (_ _ : Fin 1) => x) = Ideal.span {x} := by
  unfold minorsIdeal
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.det_fin_one, Matrix.submatrix_apply,
    Matrix.of_apply]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨Function.Embedding.refl _, Function.Embedding.refl _, h⟩⟩

lemma contra {D k : Type*} [Field k] [CommRing D] [Algebra k D] [IsLocalRing D] (a z t : D)
    (hza : z*a=0) (ht : t ∈ IsLocalRing.maximalIdeal D) (hn : ∀ n : ℕ, ¬ a ∣ z*t^n)
    (h : deepPerturbationsFlat k 1 (Matrix.of fun (_ _ : Fin 1) => a)) : False := by
  obtain ⟨n,hn'⟩ := h
  let B := Matrix.of fun (_ _ : Fin 1) => t^n
  have hf := hn' n le_rfl B (fun _ _ => Ideal.pow_mem_pow ht n)
  exact hn n (flatNecessary (k := k) a (t^n) z hza _ (minorsOne (dn a (t^n))) hf)

variable (K : Type*) [Field K]
abbrev V := MvPowerSeries (Fin 2) K
abbrev W := MvPowerSeries (Fin 1) K
abbrev S := PowerSeries (V K)
abbrev z : S K := PowerSeries.X
abbrev a : S K := PowerSeries.C (MvPowerSeries.X (0 : Fin 2))
abbrev t : S K := PowerSeries.C (MvPowerSeries.X ((0 : Fin 1).succ))
abbrev ev : V K →+* W K := PowerSeries.constantCoeff.comp (MvPowerSeries.finSuccEquiv K 1).toRingHom
abbrev g : S K →+* PowerSeries (W K) := PowerSeries.map (ev K)
abbrev I : Ideal (S K) := Ideal.span {z K} ⊓ (Ideal.span {PowerSeries.X ^ 2}).comap (g K)
abbrev R := S K ⧸ I K
abbrev q := Ideal.Quotient.mk (I K)
abbrev red : R K →+* V K := Ideal.Quotient.lift _ PowerSeries.constantCoeff fun _ hp =>
  PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hp.1)
instance nontriv : Nontrivial (R K) := (red K).domain_nontrivial
instance loc : IsLocalRing (R K) := IsLocalRing.of_surjective' (q K) Ideal.Quotient.mk_surjective
instance comp : IsAdicComplete (IsLocalRing.maximalIdeal (R K)) (R K) := by
  have := completePS K
  have : IsAdicComplete (IsLocalRing.maximalIdeal (S K)) (S K) := transferC (MvPowerSeries.finSuccEquiv K 2).toRingEquiv (IsLocalRing.maximalIdeal _)
  exact quotientComplete (I K)
lemma inMax (i : Fin 2) : q K (PowerSeries.C (MvPowerSeries.X i)) ∈ IsLocalRing.maximalIdeal (R K) := by
  intro h
  have h' := (h.map (red K)).map MvPowerSeries.constantCoeff
  simpa [red,q] using h'
lemma zsq : q K (z K) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by decide : 2 ≠ 0))
  · change g K (z K ^ 2) ∈ Ideal.span {PowerSeries.X ^ 2}
    simp [g,z]
lemma Xne {σ : Type*} (i : σ) : (MvPowerSeries.X i : MvPowerSeries σ K) ≠ 0 := by
  intro h
  have H := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simpa [MvPowerSeries.coeff_X] using H
lemma ht : (Ideal.span {q K (a K)}).height = 1 := by
  let J := Ideal.span {q K (a K)}
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (R K)).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (inMax K 0)))
  apply le_antisymm
  · obtain ⟨P,hP⟩ := Ideal.nonempty_minimalPrimes hJ
    exact (Ideal.height_mono hP.le).trans (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J P hP)
  · rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    have := hP.isPrime
    let L := RingHom.ker (red K)
    have : IsDomain (V K) := NoZeroDivisors.to_isDomain _
    have : L.IsPrime := RingHom.ker_isPrime _
    have hl : L < P := by
      refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
      · intro y hy
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
        change PowerSeries.constantCoeff r = 0 at hy
        obtain ⟨s,hs⟩ := PowerSeries.X_dvd_iff.mpr hy
        rw [hs,map_mul]
        apply P.mul_mem_right
        exact hP.isPrime.mem_of_pow_mem (n := 2) ((zsq K).symm ▸ P.zero_mem)
      · intro h
        have h' := h (hP.le (Ideal.mem_span_singleton_self (q K (a K))))
        change MvPowerSeries.X (R := K) (0 : Fin 2) = 0 at h'
        exact Xne K _ h'
    exact le_trans (by simp : 1 ≤ L.height + 1) (Ideal.height_add_one_le_of_lt_of_isPrime hl)
lemma za : q K (z K) * q K (a K) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · change g K (z K * a K) ∈ Ideal.span {PowerSeries.X ^ 2}
    simp [g,z,a,ev]
lemma ndiv (n : ℕ) : ¬ q K (a K) ∣ q K (z K) * q K (t K) ^ n := by
  rintro ⟨v,hv⟩
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  change q K (z K) * q K (t K) ^ n = q K (a K) * q K v at hv
  rw [← map_pow, ← map_mul, ← map_mul] at hv
  have hd := (Ideal.Quotient.eq.mp hv).2
  change g K (z K * t K ^ n - a K * v) ∈ Ideal.span {PowerSeries.X ^ 2} at hd
  have he : ev K (MvPowerSeries.X ((0 : Fin 1).succ)) = MvPowerSeries.X 0 := by
    change PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv K 1 (MvPowerSeries.X ((0 : Fin 1).succ))) = _
    rw [MvPowerSeries.finSuccEquiv_X_succ,PowerSeries.constantCoeff_C]
  simp only [g,z,t,a,map_sub,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C,he] at hd
  have ha : ev K (MvPowerSeries.X 0) = 0 := by simp [ev]
  simp [ha,Ideal.mem_span_singleton] at hd
  obtain ⟨v,hv⟩ := hd
  rw [pow_two, mul_assoc] at hv
  have hc := mul_left_cancel₀ PowerSeries.X_ne_zero hv
  have H := congrArg PowerSeries.constantCoeff hc
  simp at H
  exact Xne K _ H.1

universe u v
instance liftedZero : CharZero (ULift.{u} ℚ) where
  cast_injective := by
    intro n m h
    have H := congrArg (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) h
    simpa using H
instance liftedAlg : Algebra (ULift.{u} ℚ) (R (ULift.{v} ℚ)) :=
  (((algebraMap (ULift.{v} ℚ) (R (ULift.{v} ℚ))).comp ULift.ringEquiv.symm.toRingHom).comp ULift.ringEquiv.toRingHom).toAlgebra
abbrev A := Matrix.of fun (_ _ : Fin 1) => q K (a K)
lemma expected : hasExpectedCodimension 1 (A K) := by
  change (minorsIdeal 1 (A K)).height = 1
  rw [A,minorsOne,ht]
lemma notDeep (k : Type*) [Field k] [Algebra k (R K)] : ¬ deepPerturbationsFlat k 1 (A K) :=
  contra _ _ _ (za K) (inMax K _) (ndiv K)
end
end Ex111729
open Ex111729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111729.main) := by
  intro hm
  have h := (hm (ULift ℚ) (R (ULift ℚ)) (A (ULift ℚ))).1 0 (by decide) (expected _)
  exact notDeep _ _ h