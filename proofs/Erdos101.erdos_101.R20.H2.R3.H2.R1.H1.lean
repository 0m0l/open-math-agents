import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1
import Mathlib
/-! Algebraic realization by simultaneous specialization at a simple real root.
Reduction by @bennybuoy. The planar determinant and line criterion is due to @mattdorman (R7).
Finite specialization and assembly: b420. Simple root stability: 7e0f. Geometry: ce69. -/

namespace FiniteSpecialization
open IntermediateField
theorem coordinateBasis {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] {I : Type*} [Finite I] (u : I → L) :
    let E := adjoin k (Set.range u)
    let v (i : I) : E := ⟨u i,subset_adjoin _ _ ⟨i,rfl⟩⟩
    ∃ B : Finset E, (B : Set E) ⊆ Set.range v ∧
      IsTranscendenceBasis k ((↑) : B → E) ∧
      Nonempty (PowerBasis (adjoin k (Set.range ((↑) : B → E))) E) := by
  classical
  intro E v
  have gen : adjoin k (Set.range v) = ⊤ := by
    apply map_injective E.val
    rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map]
    change E = E.val.fieldRange
    exact E.fieldRange_val.symm
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) E := by
    rw [← isAlgebraic_adjoin_iff_top,gen,Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  obtain ⟨s,sub,base⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range v)
  lift s to Finset E using (Set.finite_range v).subset sub
  let : Algebra.EssFiniteType k E := IntermediateField.essFiniteType_iff.mpr
    ⟨(Set.finite_range u).toFinset,by simp [E]⟩
  let K := adjoin k (Set.range ((↑) : s → E))
  let : Algebra.IsAlgebraic K E := base.isAlgebraic_field
  let : Algebra.EssFiniteType K E := .of_comp k _ _
  let : Module.Finite K E := Algebra.finite_of_essFiniteType_of_isAlgebraic ..
  exact ⟨s,sub,base,⟨Field.powerBasisOfFiniteOfSeparable K E⟩⟩
end FiniteSpecialization

open Polynomial
namespace FiniteSpecialization
theorem relations {K E I J : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    [Algebra K E] (pb : PowerBasis K E) (u : I → E) (G : J → MvPolynomial I ℚ)
    (zeros : ∀ j, MvPolynomial.eval₂Hom (algebraMap ℚ E) u (G j) = 0) :
    ∃ U : I → K[X], ∃ V : J → K[X], (∀ i, u i = aeval pb.gen (U i)) ∧
      ∀ j, MvPolynomial.eval₂Hom (algebraMap ℚ K[X]) U (G j) = minpoly K pb.gen * V j := by
  choose U hu using fun i => pb.exists_eq_aeval' (u i)
  let h := (aeval (R := K) pb.gen).toRingHom
  have div j : minpoly K pb.gen ∣ MvPolynomial.eval₂Hom (algebraMap ℚ K[X]) U (G j) := by
    apply minpoly.dvd
    change h _ = 0
    rw [MvPolynomial.map_eval₂Hom,show h.comp (algebraMap ℚ K[X]) = algebraMap ℚ E from Subsingleton.elim ..]
    rw [show (fun i => h (U i)) = u from funext fun i => (hu i).symm]; exact zeros j
  choose V hv using div
  exact ⟨U,V,hu,hv⟩
end FiniteSpecialization

open Polynomial
namespace FiniteSpecialization
/-- Transport the division certificates to the standard fraction field. -/
theorem map_relations {k K ι : Type*} [Field k] [Field K] [Algebra ℚ k] [Algebra ℚ K]
    (e : K →+* k) (P V : K[X]) (U : ι → K[X]) (G : MvPolynomial ι ℚ)
    (eq : MvPolynomial.eval₂Hom (algebraMap ℚ K[X]) U G = P * V) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k[X]) (fun i => (U i).map e) G = P.map e * V.map e := by
  let E := Polynomial.mapRingHom e
  have out := congrArg E eq
  change E _ = E _ at out
  rwa [MvPolynomial.map_eval₂Hom,show E.comp (algebraMap ℚ K[X]) = algebraMap ℚ k[X] from Subsingleton.elim ..,map_mul] at out
end FiniteSpecialization
namespace FiniteSpecialization
open Polynomial IntermediateField
private theorem fieldChart {k E B : Type*} [Field k] [Field E] [Algebra k E]
    {v : B → E} (h : AlgebraicIndependent k v) :
    ∃ iso : FractionRing (MvPolynomial B k) ≃+* adjoin k (Set.range v),
      ∀ p : MvPolynomial B k, (iso (algebraMap _ _ p) : E) = MvPolynomial.aeval v p :=
  ⟨h.aevalEquivField.toRingEquiv,h.aevalEquivField_algebraMap_apply_coe⟩
theorem source {I J : Type} [Fintype I] (u : I → ℝ) (G : J → MvPolynomial I ℚ)
    (zeros : ∀ j, MvPolynomial.aeval u (G j) = 0) :
    ∃ (B : Type) (_ : Fintype B) (t : B → ℝ) (z : ℝ)
      (j : FractionRing (MvPolynomial B ℚ) →+* ℝ),
      (∀ p : MvPolynomial B ℚ, j (algebraMap _ _ p) = MvPolynomial.aeval t p) ∧
      ∃ (P : (FractionRing (MvPolynomial B ℚ))[X]) (U : I → (FractionRing (MvPolynomial B ℚ))[X])
        (V : J → (FractionRing (MvPolynomial B ℚ))[X]),
        (P.map j).eval z = 0 ∧ (P.map j).derivative.eval z ≠ 0 ∧
        (∀ i, (U i |>.map j).eval z = u i) ∧
        ∀ l, MvPolynomial.eval₂Hom (algebraMap ℚ _) U (G l) = P * V l := by
  classical
  let E := adjoin ℚ (Set.range u)
  let v (i : I) : E := ⟨u i,subset_adjoin _ _ ⟨i,rfl⟩⟩
  obtain ⟨B,_,base,⟨pb⟩⟩ := coordinateBasis (k := ℚ) u
  let : Algebra ℚ E := E.algebra'
  let K : IntermediateField ℚ E := adjoin ℚ (Set.range ((↑) : B → E))
  let L := FractionRing (MvPolynomial B ℚ)
  obtain ⟨iso,hiso⟩ := fieldChart base.1
  let : Module.Finite K E := pb.finite
  let emb := E.val.toRingHom
  let j := (emb.comp (algebraMap K E)).comp iso.toRingHom
  let t (b : B) : ℝ := emb b.val
  have zeros' l : MvPolynomial.eval₂Hom (algebraMap ℚ E) v (G l) = 0 := by
    apply emb.injective
    rw [map_zero,MvPolynomial.map_eval₂Hom,show emb.comp (algebraMap ℚ E) = algebraMap ℚ ℝ from Subsingleton.elim ..]
    exact zeros l
  obtain ⟨U,V,hu,hV⟩ := relations pb v G zeros'
  let tr (p : K[X]) := p.map iso.symm.toRingHom
  have ev (p : K[X]) : ((tr p).map j).eval (emb pb.gen) = emb (aeval pb.gen p) := by
    rw [show (tr p).map j = p.map (emb.comp (algebraMap K E)) by
      change (p.map iso.symm.toRingHom).map j = _; rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro x; exact congrArg (emb.comp (algebraMap K E)) (iso.apply_symm_apply x)]
    rw [Polynomial.eval_map]; exact (Polynomial.hom_eval₂ p (algebraMap K E) emb pb.gen).symm
  let P := minpoly K pb.gen
  refine ⟨B,inferInstance,t,emb pb.gen,j,?_,tr P,fun i => tr (U i),fun l => tr (V l),?_,?_,?_,?_⟩
  · intro p
    change emb ((iso (algebraMap _ _ p) : K) : E) = _
    rw [show ((iso (algebraMap _ _ p) : K) : E) = MvPolynomial.aeval ((↑) : B → E) p from hiso p]
    change emb (MvPolynomial.eval₂Hom _ _ p) = _
    rw [MvPolynomial.map_eval₂Hom,show emb.comp (algebraMap ℚ E) = algebraMap ℚ ℝ from Subsingleton.elim ..]
    rfl
  · rw [ev,minpoly.aeval,map_zero]
  · rw [Polynomial.derivative_map,show (tr P).derivative = tr P.derivative from Polynomial.derivative_map ..,ev]
    exact (map_ne_zero emb).mpr ((Algebra.IsSeparable.isSeparable K pb.gen).aeval_derivative_ne_zero (minpoly.aeval K pb.gen))
  · intro i; change ((tr (U i)).map j).eval (emb pb.gen) = u i; exact (ev (U i)).trans (congrArg emb (hu i).symm)
  · intro l; exact map_relations iso.symm.toRingHom P (V l) U (G l) (hV l)
end FiniteSpecialization

open Polynomial
open scoped nonZeroDivisors
namespace FiniteSpecialization

/-- All coefficients of all input polynomials, including divisibility witnesses,
come from the same principal open subset. -/
theorem present {R K I : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Fintype I] (F : I → K[X]) :
    ∃ D : R, D ≠ 0 ∧ ∃ e : Localization.Away D →+* K,
      Function.Injective e ∧ (∀ r, e (algebraMap R _ r) = algebraMap R K r) ∧
      ∃ A : I → (Localization.Away D)[X], ∀ i, (A i).map e = F i := by
  classical
  let C := Finset.univ.biUnion fun i => (F i).support.image (F i).coeff
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) C id
  let D : R := d.val
  have dn : D ≠ 0 := nonZeroDivisors.ne_zero d.property
  have kn := (IsFractionRing.injective R K).ne dn
  have ku : IsUnit (algebraMap R K D) := isUnit_iff_ne_zero.mpr (by simpa using kn)
  let e : Localization.Away D →+* K := IsLocalization.Away.lift D ku
  have extn (r : R) : e (algebraMap R _ r) = algebraMap R K r := IsLocalization.Away.lift_eq D ku r
  have ei : Function.Injective e := by
    apply (IsLocalization.lift_injective_iff _).2
    intro x y
    constructor
    · intro h
      simpa only [extn] using congrArg e h
    · intro h
      rw [(IsFractionRing.injective R K) h]
  have liftF i : F i ∈ (Polynomial.mapRingHom e).range := by
    apply (Polynomial.mem_map_range e).2
    intro n
    by_cases hn : (F i).coeff n = 0
    · rw [hn]; exact e.range.zero_mem
    have hc : (F i).coeff n ∈ C := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨n,Polynomial.mem_support_iff.mpr hn,rfl⟩⟩
    obtain ⟨r,hr⟩ := hd _ hc
    change algebraMap R K r = D • (F i).coeff n at hr
    rw [Algebra.smul_def] at hr
    refine ⟨algebraMap R _ r * IsLocalization.Away.invSelf D,?_⟩
    have h := congrArg e (IsLocalization.Away.mul_invSelf (S := Localization.Away D) D)
    simp only [map_mul,extn,map_one] at h
    simp only [map_mul,extn,hr]
    linear_combination (F i).coeff n * h
  choose A hA using liftF
  exact ⟨D,dn,e,ei,extn,A,hA⟩

/-- Relations over the rational prime field descend to the localization,
then specialize at any point where D is nonzero. -/
theorem zero_at_root {R K k ι : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]
    [Field k] [Algebra ℚ k] {D : R} (e : Localization.Away D →+* K)
    (inj : Function.Injective e) (g : R →+* k) (hd : g D ≠ 0)
    (P V : (Localization.Away D)[X]) (U : ι → (Localization.Away D)[X])
    (G : MvPolynomial ι ℚ)
    (rel : MvPolynomial.eval₂Hom (algebraMap ℚ K[X]) (fun i => (U i).map e) G =
      P.map e * V.map e) (z : k)
    (root : P.eval₂ (IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hd)) z = 0) :
    MvPolynomial.eval₂Hom (algebraMap ℚ k)
      (fun i => (U i).eval₂ (IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hd)) z) G = 0 := by
  let A := Localization.Away D
  let h : A[X] →+* k := Polynomial.eval₂RingHom (IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hd)) z
  let E := Polynomial.mapRingHom e
  have rat (f : ℚ →+* K[X]) : f = algebraMap ℚ K[X] := Subsingleton.elim ..
  have desc : MvPolynomial.eval₂Hom (algebraMap ℚ A[X]) U G = P * V := by
    apply Polynomial.map_injective e inj
    change E _ = E _
    rw [MvPolynomial.map_eval₂Hom,map_mul,rat (E.comp (algebraMap ℚ A[X]))]
    exact rel
  have out := congrArg h desc
  change h _ = h _ at out
  rw [MvPolynomial.map_eval₂Hom,map_mul,show h P = 0 from root,zero_mul] at out
  rwa [show h.comp (algebraMap ℚ A[X]) = algebraMap ℚ k from Subsingleton.elim ..] at out
end FiniteSpecialization


open Polynomial
namespace FiniteSpecialization
theorem clear {R : Type*} [CommRing R] (D : R) (P : (Localization.Away D)[X]) :
    ∃ H : R[X], ∃ n : ℕ, ∀ {S : Type} [CommRing S] (g : R →+* S) (hu : IsUnit (g D)),
      H.map g = C ((g D)^n) * P.map (IsLocalization.Away.lift D hu) := by
  obtain ⟨b,⟨n,rfl⟩,eq⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers D) P
  refine ⟨IsLocalization.integerNormalization (Submonoid.powers D) P,n,?_⟩
  intro S _ g hu
  let h : Localization.Away D →+* S := IsLocalization.Away.lift D hu
  have comp : h.comp (algebraMap R _) = g := RingHom.ext fun _ => IsLocalization.Away.lift_eq D hu _
  have rhs : (D ^ n) • P = C (algebraMap R _ (D ^ n)) * P := by
    ext i; simp [Algebra.smul_def]
  rw [rhs] at eq
  have out := congrArg (Polynomial.map h) eq
  simpa only [Polynomial.map_map,comp,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,IsLocalization.Away.lift_eq,map_pow,h] using out
theorem simple_iff {k : Type*} [Field k] {F H : k[X]} {c z : k} (hc : c ≠ 0)
    (eq : H = C c * F) :
    (H.eval z = 0 ∧ H.derivative.eval z ≠ 0) ↔
      (F.eval z = 0 ∧ F.derivative.eval z ≠ 0) := by simp [eq,hc]
end FiniteSpecialization

/- Specialization of a simple real root with rational parameters. -/
namespace SimpleRoot
open Filter Topology Set Polynomial SignType

noncomputable def specialize {ι : Type*} (P : Polynomial (MvPolynomial ι ℚ)) (t : ι → ℝ) :
    Polynomial ℝ := P.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) t)

private theorem parameterContinuous {ι : Type*} (P : Polynomial (MvPolynomial ι ℚ)) (z : ℝ) :
    Continuous fun t => (specialize P t).eval z := by
  simp only [specialize,Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul _ continuous_const
  change Continuous (fun t => MvPolynomial.eval₂ (algebraMap ℚ ℝ) t (P.coeff i))
  simpa only [MvPolynomial.eval₂_eq_eval_map] using
    (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) (P.coeff i)))

private theorem bracket {f : ℝ → ℝ} {z ε : ℝ} (root : f z = 0) (der : deriv f z ≠ 0)
    (hε : 0 < ε) : ∃ l u, z-ε < l ∧ l < u ∧ u < z+ε ∧ f l * f u < 0 := by
  have aux (g : ℝ → ℝ) (hr : g z = 0) (hd : 0 < deriv g z) :
      ∃ l u, z-ε < l ∧ l < u ∧ u < z+ε ∧ g l < 0 ∧ 0 < g u := by
    obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_sign_eq_of_deriv_pos hd hr)
    let s := min δ ε / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have hsd : s < δ := by dsimp [s]; linarith [min_le_left δ ε]
    have hse : s < ε := by dsimp [s]; linarith [min_le_right δ ε]
    have hl := H (y := z-s) (by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hs]; exact hsd)
    have hu := H (y := z+s) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hs]; exact hsd)
    refine ⟨z-s,z+s,by linarith,by linarith,by linarith,sign_eq_neg_one_iff.mp ?_,sign_eq_one_iff.mp ?_⟩
    · exact hl.trans (sign_neg (by linarith))
    · exact hu.trans (sign_pos (by linarith))
  rcases lt_or_gt_of_ne der with h | h
  · obtain ⟨l,u,h1,h2,h3,h4,h5⟩ := aux (fun x => -f x) (by simp [root]) (by simpa [deriv.neg] using h)
    exact ⟨l,u,h1,h2,h3,by simpa using mul_neg_of_neg_of_pos h4 h5⟩
  · obtain ⟨l,u,h1,h2,h3,h4,h5⟩ := aux f root h
    exact ⟨l,u,h1,h2,h3,mul_neg_of_neg_of_pos h4 h5⟩

theorem stable {ι : Type*} (P : Polynomial (MvPolynomial ι ℚ)) (t₀ : ι → ℝ) (z₀ : ℝ)
    (root : (specialize P t₀).eval z₀ = 0) (simple : (specialize P t₀).derivative.eval z₀ ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ q : ι → ℚ, (∀ i, t i = (q i : ℝ)) →
      ∃ z : ℝ, |z-z₀| < ε ∧ IsAlgebraic ℚ z ∧ (specialize P t).eval z = 0 := by
  classical
  obtain ⟨l,u,hl,hu,hend,hs⟩ := bracket (f := fun x => (specialize P t₀).eval x) (z := z₀) root (by simpa only [Polynomial.deriv] using simple) hε
  have cont := (parameterContinuous P l).mul (parameterContinuous P u)
  filter_upwards [cont.continuousAt.eventually_lt continuousAt_const hs] with t ht
  intro q hq
  let p := specialize P t
  change p.eval l * p.eval u < 0 at ht
  have meet : (0:ℝ) ∈ (fun x => p.eval x) '' Set.Icc l u := by
    rcases mul_neg_iff.mp ht with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact intermediate_value_Icc' hu.le p.continuous.continuousOn ⟨h2.le,h1.le⟩
    · exact intermediate_value_Icc hu.le p.continuous.continuousOn ⟨h1.le,h2.le⟩
  obtain ⟨z,hz,hroot⟩ := meet
  refine ⟨z,abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,?_,hroot⟩
  let Q := P.map (MvPolynomial.eval q)
  have he : Q.map (algebraMap ℚ ℝ) = p := by
    rw [Polynomial.map_map]
    apply congrArg (fun g => P.map g)
    ext a <;> simp [hq]
  refine ⟨Q,?_,?_⟩
  · intro h
    rw [h,Polynomial.map_zero] at he
    rw [← he] at ht
    simp at ht
  · rw [Polynomial.aeval_def,← Polynomial.eval_map,he]
    exact hroot
end SimpleRoot
namespace FiniteSpecialization
open Filter Topology Polynomial
theorem nearby {ι : Type} (P : Polynomial (MvPolynomial ι ℚ)) (t₀ : ι → ℝ) (z₀ : ℝ)
    (hr : (SimpleRoot.specialize P t₀).eval z₀ = 0)
    (hs : (SimpleRoot.specialize P t₀).derivative.eval z₀ ≠ 0)
    (S : Set ((ι → ℝ) × ℝ)) (hneigh : S ∈ 𝓝 (t₀,z₀)) :
    ∃ (q : ι → ℚ) (z : ℝ), ((fun i => (q i : ℝ)),z) ∈ S ∧
      IsAlgebraic ℚ z ∧ (SimpleRoot.specialize P (fun i => (q i : ℝ))).eval z = 0 := by
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hneigh
  obtain ⟨A,hA,B,hB,sub⟩ := hneigh
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hB
  have ev := SimpleRoot.stable P t₀ z₀ hr hs ε hε
  let cast (q : ι → ℚ) : ι → ℝ := fun i => q i
  have dense : DenseRange cast := DenseRange.piMap fun _ => Rat.denseRange_cast
  have ex := (mem_closure_iff_nhds.mp (dense t₀)) _ (inter_mem hA ev)
  obtain ⟨t,⟨ht,good⟩,q,rfl⟩ := ex
  obtain ⟨z,hz,alg,root⟩ := good q fun _ => rfl
  exact ⟨q,z,sub ⟨ht,hball (by simpa [Real.dist_eq] using hz)⟩,alg,root⟩
end FiniteSpecialization
namespace FiniteSpecialization
open Polynomial
noncomputable abbrev evT {B : Type} (t : B → ℝ) := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) t
theorem ev_cont {B : Type} (p : MvPolynomial B ℚ) : Continuous fun t => evT t p := by
  change Continuous (fun t => MvPolynomial.eval₂ (algebraMap ℚ ℝ) t p)
  simpa only [MvPolynomial.eval₂_eq_eval_map] using
    (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) p))
theorem poly_cont {B : Type} (H : (MvPolynomial B ℚ)[X]) :
    Continuous fun x : (B → ℝ) × ℝ => H.eval₂ (evT x.1) x.2 := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply continuous_finsetSum
  intro i _
  exact ((ev_cont _).comp continuous_fst).mul (continuous_snd.pow _)
theorem alg_eval {B : Type} (H : (MvPolynomial B ℚ)[X]) (q : B → ℚ) {z : ℝ}
    (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (H.eval₂ (evT (fun i => q i)) z) := by
  let C := algebraicClosure ℚ ℝ
  let a : C := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  let g : MvPolynomial B ℚ →+* C := (algebraMap ℚ C).comp (MvPolynomial.eval q)
  let e := C.val.toRingHom
  have eq : e.comp g = evT (fun i => q i) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g,e,evT]
    · intro i; simp [g,e,evT]
  exact mem_algebraicClosure_iff.mp (show H.eval₂ (evT (fun i => q i)) z ∈ C by
    rw [← eq,show z = e a from rfl,← Polynomial.hom_eval₂]
    exact (H.eval₂ g a).property)
end FiniteSpecialization
namespace FiniteSpecialization
open Polynomial Filter Topology
theorem density (I : Type) [Fintype I] (u : I → ℝ) (Gs : Finset (MvPolynomial I ℚ))
    (ε : ℝ) (hε : 0 < ε) (zero : ∀ p ∈ Gs, MvPolynomial.aeval u p = 0) :
    ∃ b : I → ℝ, (∀ i, IsAlgebraic ℚ (b i)) ∧ (∀ i, |b i - u i| < ε) ∧
      ∀ p ∈ Gs, MvPolynomial.aeval b p = 0 := by
  classical
  obtain ⟨B,fin,t,z,j,hj,P,U,V,hr,hs,hu,hv⟩ := source u (fun l : Gs => l.val) (fun l => zero l l.2)
  let R := MvPolynomial B ℚ
  let K := FractionRing R
  let F : Option (I ⊕ Gs) → K[X] := Option.elim' P (Sum.elim U V)
  obtain ⟨D,dn,e,ei,extn,A,hA⟩ := present (R := R) F
  let W := A none
  let X (i : I) := A (some (.inl i))
  let Y (l : Gs) := A (some (.inr l))
  have pw : W.map e = P := hA none
  have ux i : (X i).map e = U i := hA _
  have vy l : (Y l).map e = V l := hA _
  have hd : evT t D ≠ 0 := by rw [show evT t D = j (algebraMap R K D) from (hj D).symm]; exact (map_ne_zero j).mpr ((IsFractionRing.injective R K).ne (show D ≠ 0 from dn) ∘ (·.trans (map_zero _).symm))
  let liftT (s : B → ℝ) (h : evT s D ≠ 0) : Localization.Away D →+* ℝ :=
    IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr h)
  have eq0 : liftT t hd = j.comp e := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D)
    apply RingHom.ext
    intro r
    change (liftT t hd) (algebraMap R _ r) = j (e (algebraMap R _ r))
    rw [extn,hj]; exact IsLocalization.Away.lift_eq .. 
  obtain ⟨H,n,hH⟩ := clear D W
  have hspec : SimpleRoot.specialize H t = C ((evT t D)^n) * P.map j := by
    rw [← pw,Polynomial.map_map,← eq0]
    exact hH _ _
  have roots := (simple_iff (z := z) (pow_ne_zero n hd) hspec).mpr ⟨hr,hs⟩
  choose Hx nx specs using fun i => clear D (X i)
  let val (s : B → ℝ) (w : ℝ) (i : I) := (Hx i).eval₂ (evT s) w / (evT s D)^(nx i)
  have value (s : B → ℝ) (d : evT s D ≠ 0) w i :
      val s w i = (X i).eval₂ (liftT s d) w := by
    apply (div_eq_iff (pow_ne_zero _ d)).2
    have h := congrArg (Polynomial.eval w) (specs i (evT s) (isUnit_iff_ne_zero.mpr d))
    simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,mul_comm] using h
  have at0 i : val t z i = u i := by
    rw [value _ hd,eq0,← Polynomial.eval_map,← Polynomial.map_map,ux,hu]
  let S := {p : (B → ℝ) × ℝ | evT p.1 D ≠ 0 ∧ ∀ i, |val p.1 p.2 i - u i| < ε}
  have ns : S ∈ 𝓝 (t,z) := by
    apply Filter.Eventually.and
    · exact (((ev_cont D).comp continuous_fst).continuousAt.eventually_ne hd)
    · apply Filter.eventually_all.mpr
      intro i
      have c : ContinuousAt (fun p : (B → ℝ) × ℝ => val p.1 p.2 i) (t,z) :=
        (poly_cont _).continuousAt.div (((ev_cont D).comp continuous_fst).pow _).continuousAt (pow_ne_zero _ hd)
      exact ((c.sub continuousAt_const).abs).eventually_lt continuousAt_const (by simpa [at0] using hε)
  obtain ⟨q,w,⟨nd,close⟩,alg,rw0⟩ := nearby H t z roots.1 roots.2 S ns
  let s : B → ℝ := fun i => q i
  have rw1 : W.eval₂ (liftT s nd) w = 0 := by
    change (H.map (evT s)).eval w = 0 at rw0
    rw [hH (evT s) (isUnit_iff_ne_zero.mpr nd),Polynomial.eval_mul,Polynomial.eval_C] at rw0
    simpa only [Polynomial.eval_map] using (mul_eq_zero.mp rw0).resolve_left (pow_ne_zero _ nd)
  refine ⟨val s w,fun i => ?_,close,?_⟩
  · apply mem_algebraicClosure_iff.mp
    apply (algebraicClosure ℚ ℝ).div_mem (mem_algebraicClosure_iff.mpr (alg_eval (Hx i) q alg))
    apply (algebraicClosure ℚ ℝ).toSubalgebra.pow_mem
    have a := alg_eval (Polynomial.C D) q alg
    simp only [Polynomial.eval₂_C] at a
    exact mem_algebraicClosure_iff.mpr a
  · intro p hp
    let l : Gs := ⟨p,hp⟩
    have rel : MvPolynomial.eval₂Hom (algebraMap ℚ K[X]) (fun i => (X i).map e) p = W.map e * (Y l).map e := by
      simp only [ux,pw,vy]; exact hv l
    have h := zero_at_root e ei (evT s) nd W (Y l) X p rel w rw1
    simpa only [MvPolynomial.aeval_eq_eval₂Hom,funext (value s nd w)] using h
end FiniteSpecialization
namespace Geo82771
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
-- Planar determinant criterion from @mattdorman, reduction R7, commit 9e4a6e72802c356a6b5bdde67e82c5ca4a9fda29.
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rq, hrq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨rr, hrr⟩ := hv r
      (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 - p 0 = rq * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hq1 : q 1 - p 1 = rq * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr0 : r 0 - p 0 = rr * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr1 : r 1 - p 1 = rr * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases hpq : p = q
    · subst hpq
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨r -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · by_cases hdx : q 0 - p 0 ≠ 0
        · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            ring
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            linarith
        · push Not at hdx
          have hdy : q 1 - p 1 ≠ 0 := by
            intro hdy0
            apply hpq
            apply r2_ext <;> linarith
          refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            rw [hdx]
            have hx0 : x 0 - p 0 = 0 := by
              have hmul : (q 1 - p 1) * (x 0 - p 0) = 0 := by
                rw [hdx] at hdet
                linarith
              exact (mul_eq_zero.mp hmul).resolve_left hdy
            linarith
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdy]
            ring

lemma mem_line_iff_collinear_triple {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
  constructor
  · intro hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    obtain ⟨r, rfl⟩ := hp
    rw [collinear_triple_iff_det_zero, lineMap_coord, lineMap_coord]
    ring
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
    obtain ⟨rp, hrp⟩ := hv p
      (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton p)))
    have hrb0 : rb ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_vadd] at hrb
      exact hab hrb.symm
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨rp / rb, ?_⟩
    rw [AffineMap.lineMap_apply, hrb, hrp, vadd_vsub, smul_smul, div_mul_cancel₀ _ hrb0]

private theorem allTriple (S : Set ℝ²) :
    Collinear ℝ S ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, Collinear ℝ ({p,q,r} : Set ℝ²) := by
  constructor
  · intro h p hp q hq r hr
    apply h.subset
    rintro _ (rfl|rfl|rfl) <;> assumption
  intro h
  by_cases hs : S.Subsingleton
  · rcases hs.eq_empty_or_singleton with eq|⟨a,eq⟩
    · rw [eq]; exact collinear_empty _ _
    · rw [eq]; exact collinear_singleton _ _
  obtain ⟨a,ha,b,hb,ne⟩ := Set.not_subsingleton_iff.mp hs
  have linecol : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a,fun p hp => ?_⟩
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨t,AffineMap.lineMap_apply ..⟩
  exact linecol.subset (fun p hp => (mem_line_iff_collinear_triple ne).mpr (h _ ha _ hb _ hp))

private theorem extendPerm {α : Type} (T : Finset α) (g : α → α) (h : Set.InjOn g (T : Set α)) :
    ∃ f : Equiv.Perm α, ∀ p ∈ T, f p = g p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e,he⟩ := ih (h.mono (by simp))
    refine ⟨e.trans (Equiv.swap (e a) (g a)),?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · simp
    have ne : p ≠ a := fun eq => ha (eq ▸ hp)
    have ne' : g p ≠ g a := fun eq => ne (h (mem_insert_of_mem hp) (mem_insert_self ..) eq)
    exact (Equiv.swap_apply_of_ne_of_ne (e.injective.ne ne) (he p hp ▸ ne')).trans (he p hp)

abbrev Approx : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → ℝ) (P : Finset (MvPolynomial ι ℚ))
  (ε : ℝ), 0 < ε → (∀ p ∈ P, aeval a p = 0) → ∃ b : ι → ℝ,
    (∀ i, IsAlgebraic ℚ (b i)) ∧ (∀ i, |b i - a i| < ε) ∧ ∀ p ∈ P, aeval b p = 0

private theorem signs (approx : Approx) {ι : Type} [Fintype ι] (a : ι → ℝ)
    (P : Finset (MvPolynomial ι ℚ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ι → ℝ, (∀ i, IsAlgebraic ℚ (b i)) ∧ (∀ i, |b i-a i| < ε) ∧
      ∀ p ∈ P, aeval b p = 0 ↔ aeval a p = 0 := by
  classical
  let A : ι ⊕ ↥P → ℝ := Sum.elim a (fun p => (aeval a p.val)⁻¹)
  let E (p : P) : MvPolynomial (ι ⊕ ↥P) ℚ := if aeval a p.val = 0 then rename Sum.inl p.val
    else rename Sum.inl p.val * X (Sum.inr p) - 1
  have ev (z : ι ⊕ ↥P → ℝ) (p : P) :
      aeval z (rename Sum.inl (p.val : MvPolynomial ι ℚ)) = aeval (fun i => z (.inl i)) p.val := by
    rw [aeval_rename]; rfl
  obtain ⟨B,alg,near,zero⟩ := approx _ A (univ.image E) ε hε (by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    by_cases hp : aeval a p.val = 0
    · simp [E,hp,ev,A]
    · simp [E,hp,ev,A])
  refine ⟨fun i => B (.inl i),fun i => alg _,fun i => near _,?_⟩
  intro p hp
  let z : P := ⟨p,hp⟩
  have h := zero _ (mem_image_of_mem E (mem_univ z))
  by_cases hz : aeval a p = 0
  · simpa [E,z,hz,aeval_rename,Function.comp_def] using h
  · have h' : aeval (fun i => B (.inl i)) p * B (.inr z) - 1 = 0 := by simpa [E,z,hz,aeval_rename,Function.comp_def] using h
    exact iff_of_false (fun h0 => by rw [h0,zero_mul] at h'; norm_num at h') hz

set_option maxHeartbeats 1600000 in
theorem geometry (approx : Approx) : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1.H1 := by
  classical
  intro T x sep ε hε
  let e := fun i : Fin 2 => (PiLp.single 2 i (1:ℝ) : ℝ²)
  let A := x (e 0)
  let B := x (e 1)
  have lin (p : ℝ²) : x p = p 0*A + p 1*B := by
    have he : p = p 0 • e 0 + p 1 • e 1 := by ext i; fin_cases i <;> simp [e]
    simpa [A,B] using congrArg x he
  let y : ℝ² → ℝ := fun p => if A = 0 then p 0 else p 1
  let s : (↥T × Fin 2) → ℝ := fun z => if z.2 = 0 then x z.1.val else y z.1.val
  let u (p : T) : MvPolynomial (↥T × Fin 2) ℚ := X (p,0)
  let v (p : T) : MvPolynomial (↥T × Fin 2) ℚ := X (p,1)
  let D (p q r : T) := (u q-u p)*(v r-v p)-(v q-v p)*(u r-u p)
  let L (p : T × ↥T) := u p.1 - u p.2
  let K (t : ↥T × ↥T × ↥T) := D t.1 t.2.1 t.2.2
  let P := univ.image L ∪ univ.image K
  obtain ⟨b,alg,close,hP⟩ := signs approx s P ε hε
  let g (p : ℝ²) : ℝ² := if h : p ∈ T then WithLp.toLp 2 (fun i => b (⟨p,h⟩,i)) else p
  have coord (p : T) (i : Fin 2) : g p.val i = b (p,i) := by simp [g,p.prop]
  have inj : Set.InjOn g (T : Set ℝ²) := by
    intro p hp q hq eq
    let l : ↥T × ↥T := (⟨p,hp⟩,⟨q,hq⟩)
    have h := hP (L l) (mem_union_left _ (mem_image_of_mem L (mem_univ l)))
    have eq0 := congrArg (fun z : ℝ² => z 0) eq
    rw [coord ⟨p,hp⟩,coord ⟨q,hq⟩] at eq0
    apply sep hp hq
    simpa [L,l,u,s,sub_eq_zero] using h.mp (by simpa [L,l,u,sub_eq_zero] using eq0)
  obtain ⟨f,hf⟩ := extendPerm T g inj
  have cf (p : T) (i : Fin 2) : f p.val i = b (p,i) := by rw [hf _ p.prop,coord]
  refine ⟨f,f.injective,fun p hp => ?_,fun p hp i => ?_,?_⟩
  · rw [cf ⟨p,hp⟩]; exact close (⟨p,hp⟩,0)
  · rw [cf ⟨p,hp⟩]; exact alg _
  have tri (p q r : T) : Collinear ℝ ({f p.val,f q.val,f r.val} : Set ℝ²) ↔
      Collinear ℝ ({p.val,q.val,r.val} : Set ℝ²) := by
    rw [collinear_triple_iff_det_zero,collinear_triple_iff_det_zero]
    have hK : K (p,q,r) ∈ P := mem_union_right (univ.image L) (mem_image_of_mem K (mem_univ (p,q,r)))
    have h := hP _ hK
    change aeval b (D p q r) = 0 ↔ aeval s (D p q r) = 0 at h
    simp only [D,u,v,map_sub,map_mul,MvPolynomial.aeval_X,s,if_true,(by decide : (1 : Fin 2) ≠ 0),if_false] at h
    simp only [cf p, cf q, cf r]
    apply h.trans
    simp only [lin p.val,lin q.val,lin r.val]
    by_cases ha : A = 0
    · simp only [y,ha,if_true,mul_zero,zero_add]
      by_cases hb : B = 0
      · have eq : q.val = p.val := sep q.prop p.prop (by simp [lin,ha,hb])
        simp [eq,hb]
      · constructor <;> intro h
        · apply (mul_eq_zero.mp (show B*((q.val 0-p.val 0)*(r.val 1-p.val 1)-
               (q.val 1-p.val 1)*(r.val 0-p.val 0))=0 by linarith only [h])).resolve_left hb
        · linear_combination -B*h
    · simp only [y,ha,if_false]
      constructor <;> intro h
      · exact (mul_eq_zero.mp (show A*((q.val 0-p.val 0)*(r.val 1-p.val 1)-
            (q.val 1-p.val 1)*(r.val 0-p.val 0))=0 by linarith only [h])).resolve_left ha
      · linear_combination A*h
  intro S hS
  rw [allTriple,allTriple]
  constructor
  · intro H p hp q hq r hr
    exact (tri ⟨p,hS hp⟩ ⟨q,hS hq⟩ ⟨r,hS hr⟩).mp (H _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩)
  · rintro H _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
    exact (tri ⟨p,hS hp⟩ ⟨q,hS hq⟩ ⟨r,hS hr⟩).mpr (H _ hp _ hq _ hr)
end Geo82771

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1.H1 := Geo82771.geometry FiniteSpecialization.density
