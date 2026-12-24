import OMAStatements.S_mo_86131

open Filter Topology Polynomial NormedSpace ContinuousLinearMap
open scoped NNReal ENNReal
namespace OMA

section
variable {K : Type} [NontriviallyNormedField K]

def convergentGerm (y : K) : Subring (Germ (𝓝 y) K) where
  carrier := {g | g.Tendsto (𝓝 g.value)}
  zero_mem' := tendsto_const_nhds.germ_tendsto
  one_mem' := tendsto_const_nhds.germ_tendsto
  add_mem' := by
    intro a b ha hb
    induction a using Germ.inductionOn with | _ f =>
    induction b using Germ.inductionOn with | _ g =>
    exact ((Germ.coe_tendsto.mp ha).add (Germ.coe_tendsto.mp hb)).germ_tendsto
  mul_mem' := by
    intro a b ha hb
    induction a using Germ.inductionOn with | _ f =>
    induction b using Germ.inductionOn with | _ g =>
    exact ((Germ.coe_tendsto.mp ha).mul (Germ.coe_tendsto.mp hb)).germ_tendsto
  neg_mem' := by
    intro a ha
    induction a using Germ.inductionOn with | _ f =>
    exact (Germ.coe_tendsto.mp ha).neg.germ_tendsto

abbrev CG (y : K) := ↥(convergentGerm y)
def atCenter (y : K) : CG y →+* K := Germ.valueRingHom.comp (convergentGerm y).subtype

def constCG (y : K) : K →+* CG y :=
  ((Germ.coeRingHom (𝓝 y)).comp (Pi.constRingHom K K)).codRestrict (convergentGerm y)
    (fun _ => tendsto_const_nhds.germ_tendsto)

theorem isUnitCG {y : K} (g : CG y) (hg : atCenter y g ≠ 0) : IsUnit g := by
  obtain ⟨g,hg'⟩ := g
  induction g using Germ.inductionOn with | _ f =>
  change f y ≠ 0 at hg
  have hf : Tendsto f (𝓝 y) (𝓝 (f y)) := Germ.coe_tendsto.mp hg'
  let gi : CG y := ⟨(fun t => (f t)⁻¹), (hf.inv₀ hg).germ_tendsto⟩
  refine isUnit_iff_exists_inv.mpr ⟨gi, ?_⟩
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually (isOpen_ne.mem_nhds hg)] with t ht
  exact mul_inv_cancel₀ ht

set_option maxHeartbeats 600000 in
theorem liftAdjoin {E : Type} [Field E] [Algebra E K] {y : K} (x : K)
    (f : E →+* CG y) (hf : (atCenter y).comp f = algebraMap E K)
    (z : CG y) (hz : atCenter y z = x) (h : eval₂ f z (minpoly E x) = 0) :
    ∃ g : (↥(IntermediateField.adjoin E {x})) →+* CG y,
      (atCenter y).comp g = (IntermediateField.adjoin E {x}).subtype ∧
      g.comp (algebraMap E _) = f ∧ g (IntermediateField.AdjoinSimple.gen E x) = z := by
  let A := Algebra.adjoin E ({x} : Set K)
  let B := IntermediateField.adjoin E ({x} : Set K)
  letI : Algebra A B := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin E {x}
  have hfrac : IsFractionRing A B := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin E {x}
  let v : A := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let q : E[X] →+* A := (aeval v).toRingHom
  have hq (P : E[X]) : (q P : K) = aeval x P := (aeval_algHom_apply A.val v P).symm
  have hs : Function.Surjective q := by
    intro a
    obtain ⟨P,hP⟩ := Algebra.adjoin_eq_exists_aeval E x a
    exact ⟨P, Subtype.ext ((hq P).trans hP)⟩
  let t := eval₂RingHom f z
  have hc : (atCenter y).comp t = A.val.toRingHom.comp q := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [t,q] using DFunLike.congr_fun hf a
    · simpa [t,q,v] using hz
  have hk : RingHom.ker q ≤ RingHom.ker t := by
    intro P hP
    have hzero : aeval x P = 0 := by rw [← hq, RingHom.mem_ker.mp hP]; rfl
    obtain ⟨H,rfl⟩ := minpoly.dvd E x hzero
    exact RingHom.mem_ker.mpr (by change t (_ * _) = 0; rw [map_mul]; change eval₂ f z (minpoly E x) * t H = 0; rw [h,zero_mul])
  let g₀ := (q.liftOfSurjective hs) ⟨t,hk⟩
  have hg₀ (p : E[X]) : g₀ (q p) = t p := RingHom.liftOfSurjective_comp_apply q hs _ p
  have hr : (atCenter y).comp g₀ = A.val.toRingHom := by
    apply RingHom.ext
    intro a
    obtain ⟨p,rfl⟩ := hs a
    change atCenter y (g₀ (q p)) = _
    rw [hg₀]
    exact DFunLike.congr_fun hc p
  have hu (a : ↥(nonZeroDivisors A)) : IsUnit (g₀ a) := by
    apply isUnitCG
    change ((atCenter y).comp g₀) a ≠ 0
    rw [hr]
    exact fun hh => (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (Subtype.ext hh)
  let g : B →+* CG y := IsLocalization.lift hu
  have hg (a : A) : g (algebraMap A B a) = g₀ a := IsLocalization.lift_eq hu a
  refine ⟨g, ?_, ?_, ?_⟩
  · apply IsFractionRing.ringHom_ext (A := A)
    intro a
    change atCenter y (g (algebraMap A B a)) = _
    rw [hg]
    exact DFunLike.congr_fun hr a
  · apply RingHom.ext
    intro a
    have ha : algebraMap E B a = algebraMap A B (q (C a)) := by
      apply Subtype.ext
      change (algebraMap E K a) = (q (C a) : K)
      rw [hq, aeval_C]
    change g (algebraMap E B a) = f a
    rw [ha,hg,hg₀]
    simp [t]
  · have hx : IntermediateField.AdjoinSimple.gen E x = algebraMap A B (q X) := by
      apply Subtype.ext
      change x = (q X : K)
      rw [hq,aeval_X]
    rw [hx,hg,hg₀]
    simp [t]

end

section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

set_option maxHeartbeats 400000 in
theorem simpleRootVary {ι : Type} [Fintype ι] (d : ι → ℕ) (a : ι → K) (w : K)
    (h : (∑ i, a i * (d i : K) * w ^ (d i - 1)) ≠ 0) :
    ∃ f : (ι → K) → K, f a = w ∧ Tendsto f (𝓝 a) (𝓝 w) ∧
      ∀ᶠ b in 𝓝 a, (∑ i, b i * (f b) ^ (d i)) = ∑ i, a i * w ^ (d i) := by
  classical
  let F : ((ι → K) × K) → K := fun z => ∑ i, z.1 i * z.2 ^ (d i)
  let L₁ : ι → ((ι → K) × K) →L[K] K := fun i => (proj i).comp (fst K (ι → K) K)
  let L₂ : ((ι → K) × K) →L[K] K := snd K (ι → K) K
  let L : ((ι → K) × K) →L[K] K := ∑ i, ((a i * (d i : K) * w ^ (d i - 1)) • L₂ + (w ^ (d i)) • L₁ i)
  have hd : HasStrictFDerivAt F L (a,w) := by
    unfold F L
    apply HasStrictFDerivAt.fun_sum
    intro i hi
    have hi1 := (L₁ i).hasStrictFDerivAt (x := (a,w))
    have hi2 := (L₂.hasStrictFDerivAt (x := (a,w))).pow (d i)
    have hh : HasStrictFDerivAt (fun z : (ι → K) × K => z.1 i * z.2 ^ d i)
        (a i • ((d i • w ^ (d i - 1)) • L₂) + (w ^ d i) • L₁ i) (a,w) := hi1.mul hi2
    simpa only [smul_smul, nsmul_eq_mul, mul_assoc] using hh
  have hinv : (L ∘SL inr K (ι → K) K).IsInvertible := by
    let c : K := ∑ i, a i * (d i : K) * w ^ (d i - 1)
    let e : K ≃L[K] K := { LinearEquiv.smulOfNeZero K K c h with
      continuous_toFun := by change Continuous (fun z : K => c * z); fun_prop
      continuous_invFun := by change Continuous (fun z : K => c⁻¹ * z); fun_prop }
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    change c * z = _
    simp [c,L,L₁,L₂,Finset.sum_mul]
  refine ⟨hd.implicitFunctionOfProdDomain hinv, ?_, hd.tendsto_implicitFunctionOfProdDomain hinv,
    hd.eventually_apply_implicitFunctionOfProdDomain hinv⟩
  exact (hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl

set_option maxHeartbeats 600000 in
theorem liftRoot {E : Type} [Field E] [Algebra E K] {y : K} (x : K)
    (f : E →+* CG y) (hf : (atCenter y).comp f = algebraMap E K)
    (P : E[X]) (hp : aeval x P = 0) (hd : aeval x P.derivative ≠ 0) :
    ∃ z : CG y, atCenter y z = x ∧ eval₂ f z P = 0 := by
  classical
  let I := ↥P.support
  have hRep (i : I) : ∃ r : K → K, (r : Germ (𝓝 y) K) = (f (P.coeff i)).val := Quotient.exists_rep _
  choose r hr using hRep
  let a : I → K := fun i => algebraMap E K (P.coeff i)
  have hra (i : I) : r i y = a i := by
    change (Germ.value (r i : Germ (𝓝 y) K)) = _
    rw [hr i]
    exact DFunLike.congr_fun hf (P.coeff i)
  have ht : Tendsto (fun t (i : I) => r i t) (𝓝 y) (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [← hra i]
    have hi := (f (P.coeff i)).property
    change (f (P.coeff i)).val.Tendsto (𝓝 (f (P.coeff i)).val.value) at hi
    rw [← hr i] at hi
    exact Germ.coe_tendsto.mp hi
  have hs : (∑ i : I, a i * x ^ (i : ℕ)) = 0 := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum, ← Finset.sum_attach P.support (fun i => algebraMap E K (P.coeff i) * x ^ i)] at hp
    exact hp
  have hd' : (∑ i : I, a i * (i.val : K) * x ^ (i.val - 1)) ≠ 0 := by
    rw [derivative_apply, Polynomial.sum, map_sum] at hd
    simp only [map_mul, aeval_C, map_natCast, map_pow, aeval_X] at hd
    rw [← Finset.sum_attach P.support (fun i => algebraMap E K (P.coeff i) * (i : K) * x ^ (i-1))] at hd
    exact hd
  obtain ⟨F,hFa,hF,heq⟩ := simpleRootVary (fun i : I => i.val) a x hd'
  have hev := ht.eventually heq
  let zfun (t : K) := F (fun i : I => r i t)
  have hcenter : zfun y = x := by change F _ = x; rw [show (fun i : I => r i y) = a from funext hra,hFa]
  let z : CG y := ⟨zfun, by change Tendsto zfun (𝓝 y) (𝓝 (zfun y)); rw [hcenter]; exact hF.comp ht⟩
  refine ⟨z, hcenter, ?_⟩
  apply Subtype.ext
  change (convergentGerm y).subtype (eval₂ f z P) = 0
  rw [eval₂_eq_sum, Polynomial.sum, map_sum]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_attach P.support (fun i => (convergentGerm y).subtype (f (P.coeff i)) * ((convergentGerm y).subtype z) ^ i)]
  change (∑ i : I, (f (P.coeff i)).val * (zfun : Germ (𝓝 y) K) ^ (i : ℕ)) = 0
  simp_rw [← hr]
  rw [show (∑ i : I, (r i : Germ (𝓝 y) K) * (zfun : Germ (𝓝 y) K) ^ (i : ℕ)) =
      Germ.coeRingHom (𝓝 y) (∑ i : I, r i * zfun ^ (i : ℕ)) by simp only [map_sum,map_mul,map_pow,Germ.coe_coeRingHom]]
  apply Germ.coe_eq.mpr
  filter_upwards [hev] with t hh
  simpa [zfun,hs] using hh

set_option maxHeartbeats 500000 in
theorem liftMany [CharZero K] {y : K} (S : Subfield K) (f : S →+* CG y)
    (hf : (atCenter y).comp f = S.subtype) (s : Finset K) :
    ∃ T : Subfield K, ∃ hST : S ≤ T, (s : Set K) ⊆ T ∧
      ∃ g : T →+* CG y, (atCenter y).comp g = T.subtype ∧ g.comp (Subfield.inclusion hST) = f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, le_rfl, by simp, f, hf, rfl⟩
  | insert x s hx ih =>
    obtain ⟨T,hST,hs,g,hg,hgf⟩ := ih
    have hgm : (atCenter y).comp g = algebraMap (↥T) K := hg
    have hz : ∃ z : CG y, atCenter y z = x ∧ eval₂ g z (minpoly (↥T) x) = 0 := by
      by_cases hx : IsIntegral (↥T) x
      · have hroot := minpoly.aeval (↥T) x
        exact liftRoot x g hgm _ hroot ((minpoly.irreducible hx).separable.aeval_derivative_ne_zero hroot)
      · exact ⟨constCG y x, rfl, by simp [minpoly.eq_zero hx]⟩
    obtain ⟨z,hz,hz'⟩ := hz
    obtain ⟨g',hg',hg'g,_⟩ := liftAdjoin x g hgm z hz hz'
    let L := IntermediateField.adjoin (↥T) ({x} : Set K)
    have hTL : T ≤ L.toSubfield := fun x hx => L.algebraMap_mem (⟨x,hx⟩ : T)
    have hSL := hST.trans hTL
    refine ⟨L.toSubfield,hSL,?_,g',hg',?_⟩
    · intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact IntermediateField.subset_adjoin _ _ (by simp)
      · exact hTL (hs hz)
    · have hh : (algebraMap (↥T) ↥L).comp (Subfield.inclusion hST) = Subfield.inclusion hSL := by
        ext x
        rfl
      rw [← hh, ← RingHom.comp_assoc, hg'g, hgf]

end

section
variable {K : Type} [NontriviallyNormedField K]

theorem expPolyInject {c : K} (hc : c ≠ 0) {P : K[X]} (h : P.derivative + C c * P = 0) : P = 0 := by
  by_contra hP
  have he := congrArg (fun R : K[X] => R.coeff P.natDegree) h
  simp [coeff_derivative, coeff_C_mul, leadingCoeff_ne_zero.mpr hP,hc] at he

set_option maxHeartbeats 400000 in
theorem diffRelation {U : Set K} (ho : IsOpen U) {e : K → K}
    (he : ∀ x ∈ U, HasDerivAt e (e x) x) (n j : ℕ) (P : ℕ → K[X])
    (h : ∀ x ∈ U, (∑ i ∈ Finset.range n, (P i).eval x * (e x)^i) = 0) :
    ∀ x ∈ U, (∑ i ∈ Finset.range n,
      ((P i).derivative + C ((i : K) - j) * P i).eval x * (e x)^i) = 0 := by
  intro x hx
  have hd (i : ℕ) : HasDerivAt (fun y => (P i).eval y * (e y)^i)
      (((P i).derivative.eval x + (i : K) * (P i).eval x) * (e x)^i) x := by
    have hpow : HasDerivAt (fun y => e y ^ i) ((i : K) * e x ^ i) x := by
      cases i with
      | zero => simpa using (hasDerivAt_const x (1 : K))
      | succ i =>
        have hh := (he x hx).fun_pow (i+1)
        simpa only [Nat.succ_sub_one, pow_succ, mul_assoc] using hh
    have hEq : (P i).derivative.eval x * e x ^ i + (P i).eval x * ((i : K) * e x ^ i) =
        ((P i).derivative.eval x + (i : K) * (P i).eval x) * e x ^ i := by ring
    rw [← hEq]
    exact ((P i).hasDerivAt x).mul hpow
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) (fun i _ => hd i)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ U := ho.mem_nhds hx
  have hd0 := (hasDerivAt_const x (0 : K)).congr_of_eventuallyEq
    (show (fun y => ∑ i ∈ Finset.range n, (P i).eval y * (e y)^i) =ᶠ[𝓝 x] fun _ => 0 from
      hh.mono (fun y hy => h y hy))
  have hz := hsum.unique hd0
  simp only [eval_add, eval_mul, eval_C]
  have hid (i : ℕ) : ((P i).derivative.eval x + ((i : K) - j) * (P i).eval x) * e x ^ i =
      ((P i).derivative.eval x + (i : K) * (P i).eval x) * e x ^ i -
        (j : K) * ((P i).eval x * e x ^ i) := by ring
  simp only [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, h x hx, mul_zero, sub_zero]

variable [CharZero K]

set_option maxHeartbeats 750000 in
theorem exponentialPolys {U : Set K} (ho : IsOpen U) (hn : U.Nonempty) {e : K → K}
    (he : ∀ x ∈ U, HasDerivAt e (e x) x) (hne : ∀ x ∈ U, e x ≠ 0) :
    ∀ (n : ℕ) (P : ℕ → K[X]),
    (∀ x ∈ U, (∑ i ∈ Finset.range n, (P i).eval x * (e x)^i) = 0) →
      ∀ i < n, P i = 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ihn =>
    have aux : ∀ d : WithBot ℕ, ∀ (P : ℕ → K[X]), (P n).degree = d →
        (∀ x ∈ U, (∑ i ∈ Finset.range (n+1), (P i).eval x * (e x)^i) = 0) →
          ∀ i < n+1, P i = 0 := by
      intro d
      induction d using WellFoundedLT.induction with
      | ind d ih =>
        intro P hd h
        by_cases hP : P n = 0
        · have h₀ (x) (hx : x ∈ U) : (∑ i ∈ Finset.range n, (P i).eval x * e x ^ i) = 0 := by
            simpa [Finset.sum_range_succ, hP] using h x hx
          intro i hi
          by_cases hlt : i < n
          · exact ihn P h₀ i hlt
          · rwa [show i = n by omega]
        let Q : ℕ → K[X] := fun i => (P i).derivative + C ((i : K) - n) * P i
        have hQ : Q n = (P n).derivative := by simp [Q]
        have hdeg : (Q n).degree < d := by rw [hQ, ← hd]; exact degree_derivative_lt hP
        have hz := ih _ hdeg Q rfl (diffRelation ho he (n+1) n P h)
        have h₀ (i : ℕ) (hi : i < n) : P i = 0 := by
          apply expPolyInject (c := (i : K) - n)
          · exact sub_ne_zero.mpr (fun heq => hi.ne (Nat.cast_injective heq))
          · exact hz i (by omega)
        have hzero (x : K) (hx : x ∈ U) : (P n).eval x = 0 := by
          have hh := h x hx
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by rw [h₀ i (Finset.mem_range.mp hi), eval_zero, zero_mul]), zero_add] at hh
          exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ (hne x hx))
        have hfin : U.Finite := ((P n).finite_setOfPred_isRoot hP).subset hzero
        obtain ⟨v,hv⟩ := hn
        have hcl : IsClosed (U \ {v}) := (hfin.subset Set.sdiff_subset).isClosed
        have hop := IsOpen.sdiff ho hcl
        have hh : U \ (U \ {v}) = {v} := by
          ext z
          constructor
          · intro hz
            by_contra hn'
            exact hz.2 ⟨hz.1,hn'⟩
          · intro hz
            rw [Set.mem_singleton_iff] at hz
            subst z
            exact ⟨hv, fun h => h.2 rfl⟩
        exact (not_isOpen_singleton v (hh ▸ hop)).elim
    intro P h
    exact aux _ P rfl h

end

theorem countPoly (F : Type) [Semiring F] [Countable F] : Countable (Polynomial F) := by
  classical
  let v (P : F[X]) : ℕ →₀ F := Finsupp.onFinset P.support P.coeff (fun i h => mem_support_iff.mpr h)
  apply Function.Injective.countable (f := v)
  intro P Q h
  apply Polynomial.ext
  intro i
  exact DFunLike.congr_fun h i

set_option maxHeartbeats 800000 in
theorem clearRelation {K E : Type} [Field K] [Field E] [Algebra E K] (x y : K)
    (h : ∀ Q : (E[X])[X], Q ≠ 0 → eval₂ (aeval x : E[X] →ₐ[E] K).toRingHom y Q ≠ 0) :
    Transcendental (↥(IntermediateField.adjoin E {x})) y := by
  let A := Algebra.adjoin E ({x} : Set K)
  let L := IntermediateField.adjoin E ({x} : Set K)
  letI : Algebra A L := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin E {x}
  have hfr : IsFractionRing A L := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin E {x}
  have htw : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfrac := IsFractionRing.isAlgebraic_iff (↥A) (↥L) K (x := y)
  intro hAlg
  obtain ⟨Q,hQ,hEv⟩ := hfrac.mpr hAlg
  let a : A := ⟨x,Algebra.subset_adjoin (by simp)⟩
  let b : Polynomial E →+* A := (aeval a).toRingHom
  have hsur : Function.Surjective b := by
    intro v
    obtain ⟨P,hP⟩ := Algebra.adjoin_eq_exists_aeval E x v
    exact ⟨P, Subtype.ext ((aeval_algHom_apply A.val a P).symm.trans hP)⟩
  obtain ⟨Q',hQ'⟩ := map_surjective b hsur Q
  have hnz : Q' ≠ 0 := by intro heq; apply hQ; simpa only [heq, Polynomial.map_zero] using hQ'.symm
  apply h Q' hnz
  have hc : (algebraMap (↥A) K).comp b = (aeval x : E[X] →ₐ[E] K).toRingHom := by
    apply RingHom.ext
    intro p
    exact (aeval_algHom_apply A.val a p).symm
  rw [← hc, ← eval₂_map, hQ']
  exact hEv

set_option maxHeartbeats 1000000 in
theorem genericExp {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    {E : Type} [Field E] [Countable E] [Algebra E K] {U : Set K}
    (ho : IsOpen U) (hn : U.Nonempty) {e : K → K}
    (he : ∀ x ∈ U, HasDerivAt e (e x) x) (hne : ∀ x ∈ U, e x ≠ 0) :
    ∃ x ∈ U, Transcendental (↥(IntermediateField.adjoin E {x})) (e x) := by
  classical
  have hc₁ : Countable (Polynomial E) := countPoly E
  have hc₂ : Countable (Polynomial (Polynomial E)) := countPoly _
  let B := {Q : Polynomial (Polynomial E) // Q ≠ 0}
  let Z (Q : B) : Set U := {x | eval₂ (aeval (x : K)).toRingHom (e x) Q.val ≠ 0}
  have hsum (Q : B) (x : K) : eval₂ (aeval x).toRingHom (e x) Q.val =
      ∑ i ∈ Finset.range (Q.val.natDegree + 1), ((Q.val.coeff i).map (algebraMap E K)).eval x * (e x)^i := by
    rw [eval₂_eq_sum_range]
    simp [aeval_def, eval_map]
  have hOp (Q : B) : IsOpen (Z Q) := by
    apply isOpen_ne_fun _ continuous_const
    rw [show (fun x : U => eval₂ (aeval (x : K)).toRingHom (e x) Q.val) =
        fun x : U => ∑ i ∈ Finset.range (Q.val.natDegree + 1), ((Q.val.coeff i).map (algebraMap E K)).eval (x : K) * (e x)^i from
      funext (fun x => hsum Q x)]
    have hcont : Continuous (fun x : U => e x) :=
      continuousOn_iff_continuous_domRestrict.mp (fun x hx => (he x hx).continuousAt.continuousWithinAt)
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul _ (hcont.pow i)
    exact ((Q.val.coeff i).map (algebraMap E K)).continuous.comp continuous_subtype_val
  have hD (Q : B) : Dense (Z Q) := by
    apply dense_iff_inter_open.mpr
    intro V hv hvn
    by_contra hV
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hv
    let V' := U ∩ W
    have hn' : V'.Nonempty := by
      obtain ⟨v,hv⟩ := hvn
      exact ⟨v, v.property,hv⟩
    have hVan (x : K) (hx : x ∈ V') : eval₂ (aeval x).toRingHom (e x) Q.val = 0 := by
      by_contra hne'
      exact hV ⟨⟨x,hx.1⟩, hx.2, hne'⟩
    have hCoeff := exponentialPolys (ho.inter hWo) hn' (fun x hx => he x hx.1) (fun x hx => hne x hx.1)
      (Q.val.natDegree + 1) (fun i => (Q.val.coeff i).map (algebraMap E K))
      (fun x hx => (hsum Q x).symm.trans (hVan x hx))
    apply Q.property
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    by_cases hi : i < Q.val.natDegree + 1
    · exact (map_injective _ (algebraMap E K).injective) ((hCoeff i hi).trans (Polynomial.map_zero _).symm)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hbaire : BaireSpace U := ho.baireSpace
  have hneU : Nonempty U := hn.to_subtype
  have hc : Countable B := inferInstanceAs (Countable {Q : Polynomial (Polynomial E) // Q ≠ 0})
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen hOp hD).nonempty
  refine ⟨x, x.property, clearRelation (x : K) (e x) ?_⟩
  intro Q hQ
  exact Set.mem_iInter.mp hx ⟨Q,hQ⟩

section
variable {K : Type} [Field K]

theorem polyModel {ι : Type} (P : MvPolynomial ι K) (S : Subfield K)
    (h : ∀ a ∈ P.support, P.coeff a ∈ S) : ∃ Q : MvPolynomial ι S, MvPolynomial.map S.subtype Q = P := by
  classical
  refine ⟨∑ a ∈ P.support.attach, MvPolynomial.monomial a.val ⟨P.coeff a, h a.val a.property⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, Subfield.coe_subtype]
  rw [Finset.sum_attach P.support (fun a => MvPolynomial.monomial a (P.coeff a))]
  exact MvPolynomial.support_sum_monomial_coeff P

variable [CharZero K]

theorem countAdjoin (s : Set K) [Countable s] : Countable (↥(IntermediateField.adjoin ℚ s)) := by
  classical
  let A := Algebra.adjoin ℚ s
  let F := IntermediateField.adjoin ℚ s
  have hc : Countable (MvPolynomial s ℚ) := by
    let v (P : MvPolynomial s ℚ) : (s →₀ ℕ) →₀ ℚ := Finsupp.onFinset P.support (fun a => P.coeff a)
      (fun a ha => MvPolynomial.mem_support_iff.mpr ha)
    apply Function.Injective.countable (f := v)
    intro P Q h
    apply MvPolynomial.ext
    intro a
    exact DFunLike.congr_fun h a
  have ha : Countable A := by
    let f : MvPolynomial s ℚ → A := fun P => ⟨MvPolynomial.aeval Subtype.val P, by
      change _ ∈ Algebra.adjoin ℚ s
      rw [Algebra.adjoin_eq_range]
      exact ⟨P,rfl⟩⟩
    apply Function.Surjective.countable (f := f)
    intro a
    have ha := a.property
    change (a : K) ∈ Algebra.adjoin ℚ s at ha
    rw [Algebra.adjoin_eq_range] at ha
    obtain ⟨P,hP⟩ := ha
    exact ⟨P, Subtype.ext hP⟩
  letI : Algebra A F := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin ℚ s
  have hf : IsFractionRing A F := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin ℚ s
  apply Function.Surjective.countable (f := fun a : A × A => algebraMap A F a.1 / algebraMap A F a.2)
  intro x
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective A x
  exact ⟨(a,b), hab⟩

end

theorem evalFun {K E ι : Type} [CommRing K] [CommRing E] (j : E →+* K) (w : ι → K → K)
    (Q : MvPolynomial ι E) :
    (fun t => MvPolynomial.eval₂ j (fun i => w i t) Q) =
      MvPolynomial.eval₂ ((Pi.constRingHom K K).comp j) w Q := by
  funext t
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP,hQ, MvPolynomial.eval₂_add]
  | mul_X P i hP => simp [hP,MvPolynomial.eval₂_mul]

set_option maxHeartbeats 800000 in
theorem moveOutput {K E : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [Field E] [Algebra E K] {n : ℕ} (Q : MvPolynomial (Fin 2 ⊕ Fin n) E)
    (x : E) {y : K} (hy : Transcendental E y) (w : Fin n → K)
    (hw : MvPolynomial.eval₂ (algebraMap E K)
      (Sum.elim (fun i : Fin 2 => if i = 0 then algebraMap E K x else y) w) Q = 0) :
    ∃ y' : K, y' ≠ y ∧ ∃ w' : Fin n → K, MvPolynomial.eval₂ (algebraMap E K)
      (Sum.elim (fun i : Fin 2 => if i = 0 then algebraMap E K x else y') w') Q = 0 := by
  classical
  let S := IntermediateField.adjoin E ({y} : Set K)
  let f := (constCG y).comp (algebraMap E K)
  let v : CG y := ⟨(id : K → K), tendsto_id.germ_tendsto⟩
  have hm : minpoly E y = 0 := minpoly.eq_zero (fun hi => hy hi.isAlgebraic)
  obtain ⟨g,hg,hgf,hgv⟩ := liftAdjoin y f (by rfl) v (by rfl) (by rw [hm, eval₂_zero])
  let s := Finset.univ.image w
  obtain ⟨T,hST,hs,G,hG,hGg⟩ := liftMany S.toSubfield g hg s
  let j : E →+* T := (Subfield.inclusion hST).comp (algebraMap E ↥S)
  let Y : T := Subfield.inclusion hST (IntermediateField.AdjoinSimple.gen E y)
  let W (i : Fin n) : T := ⟨w i, hs (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let u := Sum.elim (fun i : Fin 2 => if i = 0 then j x else Y) W
  have hu : MvPolynomial.eval₂ j u Q = 0 := by
    apply T.subtype.injective
    rw [map_zero, MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map]
    change MvPolynomial.eval₂ (algebraMap E K) _ Q = 0
    convert hw using 2
    funext i
    cases i with
    | inl i => by_cases hh : i = 0 <;> simp [u,hh,j,Y] <;> rfl
    | inr i => rfl
  have hGj : G.comp j = f := by
    unfold j
    rw [← RingHom.comp_assoc,hGg,hgf]
  have hGY : G Y = v := by
    change (G.comp (Subfield.inclusion hST)) (IntermediateField.AdjoinSimple.gen E y) = v
    rw [hGg,hgv]
  have hreps (i : Fin n) : ∃ a : K → K, (a : Germ (𝓝 y) K) = (G (W i)).val := Quotient.exists_rep _
  choose a ha using hreps
  have hgerm := congrArg ((convergentGerm y).subtype.comp G) hu
  rw [map_zero, MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map, RingHom.comp_assoc, hGj] at hgerm
  let m (t : K) := Sum.elim (fun i : Fin 2 => if i = 0 then algebraMap E K x else t) (fun i => a i t)
  have hg' : (Germ.coeRingHom (𝓝 y)) (fun t => MvPolynomial.eval₂ (algebraMap E K) (m t) Q) = 0 := by
    rw [evalFun (algebraMap E K) (fun i t => m t i) Q, MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map]
    have hh : ((convergentGerm y).subtype.comp G) ∘ u =
        (Germ.coeRingHom (𝓝 y)) ∘ (fun i t => m t i) := by
      funext i
      cases i with
      | inl i =>
        by_cases h : i = 0
        · have hh := DFunLike.congr_fun hGj x
          change G (j x) = f x at hh
          change (G (u (Sum.inl i))).val = _
          simp [m,u,h,hh,f,constCG]
          exact Filter.EventuallyEq.rfl
        · change (G (u (Sum.inl i))).val = _
          simp [m,u,h,hGY,v]
          exact Filter.EventuallyEq.rfl
      | inr i => exact (ha i).symm
    exact hh ▸ hgerm
  have ev : ∀ᶠ t in 𝓝 y, MvPolynomial.eval₂ (algebraMap E K) (m t) Q = 0 := Germ.coe_eq.mp hg'
  have ev' : ∀ᶠ t in 𝓝[≠] y, MvPolynomial.eval₂ (algebraMap E K) (m t) Q = 0 :=
    ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (ev'.and self_mem_nhdsWithin).exists
  exact ⟨t,ht',fun i => a i t,ht⟩

theorem expRadiusLower (p : ℕ) [hp : Fact p.Prime] :
    (((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ (expSeries (Padic p) (Padic p)).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv]
  have hval : padicValNat p n.factorial ≤ n := by
    have h : (p - 1) * padicValNat p n.factorial ≤ n := (sub_one_mul_padicValNat_factorial (p := p) n).le.trans (Nat.sub_le _ _)
    have hle : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    exact (Nat.le_mul_of_pos_left _ hle).trans h
  have hh : ‖(n.factorial : Padic p)‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) := by
    rw [← Rat.cast_natCast, Padic.eq_padicNorm]
    unfold padicNorm
    simp [Nat.factorial_ne_zero, padicValRat.of_nat]
  rw [hh, zpow_neg, inv_inv, zpow_natCast]
  push_cast
  rw [inv_pow]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hge : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rw [← div_eq_mul_inv, div_le_one (pow_pos hpos _)]
  exact pow_le_pow_right₀ hge hval

open S_mo_86131

theorem expSmall {p : ℕ} [hp : Fact p.Prime] {x : Padic p}
    (hx : ‖x‖ < (p : ℝ)⁻¹ ^ 2) :
    x ∈ expDomain p ∧ x ∈ Metric.eball 0 (expSeries (Padic p) (Padic p)).radius := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hlt : (p : ℝ)⁻¹ < 1 := by simpa only [Padic.norm_p] using (Padic.norm_p_lt_one (p := p))
  have hle : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := by nlinarith
  constructor
  · let c := if p = 2 then (4 : Padic p) else (p : Padic p)
    have hc : (p : ℝ)⁻¹ ^ 2 ≤ ‖c‖ := by
      dsimp [c]
      split_ifs with he
      · subst p
        rw [show (4 : Padic 2) = ((2 : ℕ) : Padic 2) ^ 2 by norm_num, norm_pow, Padic.norm_p]
      · rwa [Padic.norm_p]
    have hcn : c ≠ 0 := norm_pos_iff.mp ((sq_pos_of_pos hp0).trans_le hc)
    have ht : ‖x / c‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hcn)]
      exact hx.le.trans hc
    refine ⟨⟨x / c, ht⟩, ?_⟩
    change x = c * (x / c)
    field_simp
  · refine lt_of_lt_of_le ?_ (expRadiusLower p)
    rw [edist_zero_right]
    change ((‖x‖₊ : ℝ≥0) : ℝ≥0∞) < _
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    exact hx.trans_le hle

end OMA

open OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_86131.main := by
  classical
  intro p hp
  rintro ⟨n, P, hP⟩
  let K := Padic p
  let s := P.support.image (fun a => P.coeff a)
  let E := (IntermediateField.adjoin ℚ (s : Set K)).toSubfield
  have hct : Countable E := countAdjoin (s : Set K)
  obtain ⟨Q,hQ⟩ := polyModel P E (fun a ha => IntermediateField.subset_adjoin _ _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
  let U : Set K := {x | ‖x‖ < (p : ℝ)⁻¹ ^ 2}
  have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hn : U.Nonempty := ⟨0, by change ‖(0 : K)‖ < _; rw [norm_zero]; positivity⟩
  have hb (x : K) (hx : x ∈ U) := (expSmall hx).2
  obtain ⟨x,hx,ht⟩ := genericExp (E := ↥E) ho hn
    (fun x hx => hasDerivAt_exp_of_mem_ball (hb x hx))
    (fun x hx => (isUnit_exp_of_mem_ball (hb x hx)).ne_zero)
  let y : K := exp x
  have hs := expSeries_div_hasSum_exp_of_mem_ball K x (hb x hx)
  obtain ⟨w,hw⟩ := (hP x y).mp ⟨(expSmall hx).1, hs⟩
  let L := IntermediateField.adjoin (↥E) ({x} : Set K)
  let xL := IntermediateField.AdjoinSimple.gen (↥E) x
  let R := MvPolynomial.map (algebraMap (↥E) ↥L) Q
  have hmap : (algebraMap (↥L) K).comp (algebraMap (↥E) ↥L) = E.subtype := rfl
  have hEval (b : K) (a : Fin n → K) : MvPolynomial.eval₂ (algebraMap (↥L) K)
      (Sum.elim (fun i : Fin 2 => if i = 0 then algebraMap (↥L) K xL else b) a) R =
      MvPolynomial.eval (Sum.elim (fun i : Fin 2 => if i = 0 then x else b) a) P := by
    rw [← hQ, MvPolynomial.eval_map]
    unfold R
    rw [MvPolynomial.eval₂_map,hmap]
    rfl
  obtain ⟨b,hby,a,ha⟩ := moveOutput R xL ht w ((hEval y w).trans hw)
  have hsum := ((hP x b).mpr ⟨a,(hEval b a).symm ▸ ha⟩).2
  exact hby (hsum.unique hs)
