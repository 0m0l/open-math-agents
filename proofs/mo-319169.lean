import OMAStatements.S_mo_319169
import Mathlib

-- Problem: mo-319169
-- Upstream: https://mathoverflow.net/questions/319169
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319169
open IsLocalRing Polynomial OMA.S_mo_319169

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma impossible [Countable R] {B : Type} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (f : B →+* R) (hf : Function.Surjective f) : False := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat R
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨b,hb⟩ := hf t
  have bm : b ∈ maximalIdeal B := fun h : IsUnit b => ht.not_isUnit (hb ▸ h.map f)
  have step (n : ℕ) (x : B) : ∃ y : B, x - y ∈ maximalIdeal B ^ n ∧
      f y - g n ∉ maximalIdeal R ^ (n+1) := by
    by_cases h : f x - g n ∈ maximalIdeal R ^ (n+1)
    · refine ⟨x + b^n, by simpa using Ideal.pow_mem_pow bm n, fun hy => ?_⟩
      have hh := (maximalIdeal R ^ (n+1)).sub_mem hy h
      rw [map_add, map_pow, hb, show f x + t^n - g n - (f x - g n) = t^n by ring,
        (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        pow_dvd_pow_iff ht.ne_zero ht.not_isUnit] at hh
      omega
    · exact ⟨x, by simp, h⟩
  choose s hs using step
  let a : ℕ → B := Nat.rec 0 s
  have hseq {m n : ℕ} (h : m ≤ n) : a m - a n ∈ maximalIdeal B ^ m := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [← sub_add_sub_cancel (a m) (a n) (a (n+1))]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hn (hs n (a n)).1)
  have eq (m : ℕ) : maximalIdeal B ^ m • (⊤ : Submodule B B) = maximalIdeal B ^ m := by
    change maximalIdeal B ^ m * (⊤ : Ideal B) = _
    simp
  obtain ⟨z,hz⟩ := IsPrecomplete.prec (I := maximalIdeal B) (M := B) inferInstance
    (f := a) (fun {m n} h => by rw [SModEq.sub_mem, eq]; exact hseq h)
  obtain ⟨n,hn⟩ := hg (f z)
  have h := hz (n+1)
  rw [SModEq.sub_mem, eq] at h
  have hm := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow, map_sub, ← hn] at hm
  exact (hs n (a n)).2 (Ideal.pow_right_mono
    (((local_hom_TFAE f).out 0 2).mp (IsLocalHom.of_surjective f hf)) _ hm)

lemma noNode {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] [Algebra R L]
    (u : L →+* R) (hu : ∀ r, u (algebraMap R L r) = r)
    (t : R) (ht : Ideal.span {t} = maximalIdeal R)
    (e : AdicCompletion (maximalIdeal L) L ≃ₐ[R] NodeModel R t) : False := by
  let q := AdicCompletion.evalₐ (maximalIdeal L) 2
  let F : MvPowerSeries (Fin 2) R →+* L ⧸ maximalIdeal L ^ 2 :=
    q.toRingHom.comp (e.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _))
  have sur : Function.Surjective F :=
    (AdicCompletion.surjective_evalₐ _ _).comp (e.symm.surjective.comp Ideal.Quotient.mk_surjective)
  have hu' := IsLocalHom.of_surjective u (fun r => ⟨_,hu r⟩)
  have get (i : Fin 2) : ∃ a : L, Ideal.Quotient.mk (maximalIdeal L ^ 2) a =
      F (MvPowerSeries.X i) ∧ u a ∈ maximalIdeal R := by
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (F (MvPowerSeries.X i))
    refine ⟨a,ha,?_⟩
    have hm : a ∈ maximalIdeal L := by
      intro h
      have hh := IsUnit.map (Ideal.Quotient.mk (maximalIdeal L ^ 2)) (show IsUnit a from h)
      rw [ha] at hh
      have nt : Nontrivial (L ⧸ maximalIdeal L ^ 2) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) (Ideal.pow_le_self (by decide)))
      have := IsLocalHom.of_surjective F sur
      have hx := (isUnit_map_iff F _).mp hh
      simp [MvPowerSeries.isUnit_iff_constantCoeff] at hx
    have hle : maximalIdeal L ≤ (maximalIdeal R).comap u := ((local_hom_TFAE u).out 0 3).mp hu'
    exact hle hm
  obtain ⟨a,ha,ha'⟩ := get 0
  obtain ⟨b,hb,hb'⟩ := get 1
  have h : a*b - algebraMap R L t ∈ maximalIdeal L ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha, hb, ← map_mul]
    have rel : F (MvPowerSeries.X 0 * MvPowerSeries.X 1 -
        algebraMap R (MvPowerSeries (Fin 2) R) t) = 0 := by
      change q (e.symm (Ideal.Quotient.mk _ _)) = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
        map_zero, map_zero]
    rw [map_sub] at rel
    rw [sub_eq_zero.mp rel]
    change q (e.symm (algebraMap R (NodeModel R t) t)) - _ = _
    rw [e.symm.commutes]
    exact sub_self _
  have hm := Ideal.mem_map_of_mem u h
  rw [map_sub,map_mul,hu,Ideal.map_pow] at hm
  have hd := Ideal.pow_right_mono (((local_hom_TFAE u).out 0 2).mp hu') 2 hm
  have hmul : u a * u b ∈ maximalIdeal R ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha' hb'
  have ht2 := (maximalIdeal R ^ 2).sub_mem hmul hd
  rw [sub_sub_cancel, ← ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht2
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht.symm
  exact absurd ((pow_dvd_pow_iff hi.ne_zero hi.not_isUnit (n := 2) (m := 1)).mp
    (by simpa using ht2)) (by decide)

lemma fiber (R : Type) [CommRing R] [IsLocalRing R] :
    SemistableFiber (ResidueField R) (SpecialFiber R R[X]) := by
  let k := ResidueField R
  let e : k[X] ≃+* SpecialFiber R R[X] := (polyEquivTensor R k).toRingEquiv
  have hr := IsRegularRing.of_ringEquiv e
  refine ⟨isReduced_of_injective e.symm e.symm.injective, ?_, fun q _ => Or.inl ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add]
  · infer_instance

lemma counter (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Countable R] [IsAlgClosed (ResidueField R)]
    (H : type_of% @OMA.S_mo_319169.main) : False := by
  let v := evalRingHom (0 : R)
  have vs : Function.Surjective v := fun r => ⟨C r, eval_C⟩
  let p := (maximalIdeal R).comap v
  have hp : p.IsMaximal := Ideal.comap_isMaximal_of_surjective v vs
  have hd : ringKrullDim R[X] = 2 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one]
    norm_num
  have he : p.comap (algebraMap R R[X]) = maximalIdeal R := by
    ext x
    change eval 0 (C x) ∈ maximalIdeal R ↔ _
    rw [eval_C]
  have hr : IsRegularRing R := inferInstance
  have hrp : IsRegularRing R[X] := Polynomial.isRegularRing_of_isRegularRing R
  have hh := H R R[X] hd (fiber R) p he (IsRegularRing.isRegularLocalRing_localization p)
  rcases hh with hh | ⟨t,ht,⟨e⟩⟩
  · obtain ⟨e⟩ := hh
    exact impossible (PowerSeries.constantCoeff.comp e.toRingEquiv.toRingHom)
      ((show Function.Surjective (PowerSeries.constantCoeff (R := R)) from
        fun r => ⟨_, PowerSeries.constantCoeff_C r⟩).comp e.surjective)
  · let L := Localization.AtPrime p
    have hu : ∀ y : p.primeCompl, IsUnit (v y) := fun y => notMem_maximalIdeal.mp y.property
    apply noNode (IsLocalization.lift (S := L) hu) _ t ht e
    intro r
    change IsLocalization.lift (S := L) hu (algebraMap R[X] L (C r)) = r
    rw [IsLocalization.lift_eq]
    exact eval_C

lemma exampleRing (k : Type) [Field k] [Countable k] [IsAlgClosed k]
    (H : type_of% @OMA.S_mo_319169.main) : False := by
  let v := evalRingHom (0 : k)
  have vs : Function.Surjective v := fun r => ⟨C r, eval_C⟩
  let p := RingHom.ker v
  have hp : p.IsMaximal := RingHom.ker_isMaximal_of_surjective v vs
  have hn : p ≠ ⊥ := by
    intro h
    have hx : X ∈ p := by simp [p,v]
    rw [h, Ideal.mem_bot] at hx
    exact X_ne_zero hx
  let D := Localization.AtPrime p
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] hn D
  let e : k ≃+* ResidueField D := (RingHom.quotientKerEquivOfSurjective vs).symm.trans
    (RingEquiv.ofBijective _ p.bijective_algebraMap_quotient_residueField)
  have hc := IsAlgClosed.of_ringEquiv k _ e
  have hpol : Countable k[X] := by
    apply Function.Injective.countable (f := fun a : k[X] => (a.toFinsupp.coeff : ℕ →₀ k))
    intro a b h
    ext i
    exact DFunLike.congr_fun h i
  have hcount : Countable D := Function.Surjective.countable (IsLocalization.mk'_surjective (M := p.primeCompl) (S := D))
  exact counter D H

end OMA.Aux_mo_319169

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319169.main) := by
  have hc : Countable (AlgebraicClosure (ZMod 2)) := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max (ZMod 2) (AlgebraicClosure (ZMod 2))).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  exact OMA.Aux_mo_319169.exampleRing (AlgebraicClosure (ZMod 2))
