import OMAReductions.R_mo_289073_R1

-- Source: https://mathoverflow.net/questions/289073
-- Credit: @magician-blue

/-! # A weak Lang–Weil bound for principal opens over finite fields -/

namespace OMA.KacQuasifree.H1

private abbrev KacMatrixGroup (K : Type*) [Field K] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) K

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91
theorem natDegree_eval₂_le {ι S K : Type*} [CommSemiring S] [CommSemiring K]
    (c : S →+* Polynomial K) (hc : ∀ a, (c a).natDegree = 0)
    (f : ι → Polynomial K) (p : MvPolynomial ι S) {D : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ c f p).natDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [hc, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ s.support, (f i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

section RingFormulas

open FirstOrder.Ring

/-- Use the dual coordinate action when `dual` is true and the standard action otherwise. -/
def coordinateAction {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    KacMatrixGroup K n → (Fin n → K) → Fin n → K :=
  if dual then S_mo_289073.dualAct else S_mo_289073.stdAct

open S_mo_289073 in
private theorem coordinateAction_one_mul {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    (∀ x : Fin n → K, coordinateAction dual (1 : KacMatrixGroup K n) x = x) ∧
      ∀ (g h : KacMatrixGroup K n) (x : Fin n → K),
        coordinateAction dual (g * h) x = coordinateAction dual g (coordinateAction dual h x) := by
  cases dual
  · refine ⟨fun _ => Matrix.one_mulVec _, fun g h x => ?_⟩
    simpa only [coordinateAction, if_false, Bool.false_eq_true, stdAct, Units.val_mul] using
      (Matrix.mulVec_mulVec x (g : Matrix (Fin n) (Fin n) K) (h : Matrix (Fin n) (Fin n) K)).symm
  · constructor
    · intro x
      simp [coordinateAction, dualAct]
    · intro g h x
      simp only [coordinateAction, if_true, dualAct, mul_inv_rev, Units.val_mul,
        Matrix.transpose_mul, Matrix.mulVec_mulVec]

end RingFormulas

open scoped Cardinal

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/ProjectiveEmbeddings/AffineJoin.lean

open MvPolynomial in
/-- The affine coordinate ring, defined using the polynomials vanishing
on the given set of points. -/
abbrev AffineCoordinateRing {K ι : Type} [Field K] (S : Set (ι → K)) :=
  MvPolynomial ι K ⧸ vanishingIdeal K S

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial S_mo_289073
open scoped Cardinal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L109
private theorem integral_dimension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h
  · apply iSup_le
    intro l
    let Q := Classical.choice (Ideal.nonempty_primesOver (S := S) l.head.asIdeal)
    obtain ⟨L, hl, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q.val
    exact le_sSup ⟨L, congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L121
private theorem exists_dimension_eq_trdeg {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg K A = (d : Cardinal) := by
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  algebraize [g.toRingHom]
  let : Algebra.IsIntegral P A := ⟨hint⟩
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp (A := A)
  refine ⟨d, ?_, ?_⟩
  · rw [integral_dimension (R := P), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · simpa using hb.cardinalMk_eq_trdeg.symm

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/AlgebraicGeometry/RationalPoint/Image.lean#L71
private theorem exists_scheme_lift_of_mem_range {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ Y)
    {S : Set X} (hS : IsLocallyClosed S) (hp : p (IsLocalRing.closedPoint K) ∈ f '' S) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ f = p ∧ q (IsLocalRing.closedPoint K) ∈ S := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
    (IsLocalRing.closedPoint K) hxp
  let a := pullback.fst f p
  let b := pullback.snd f p
  let : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨y, hyS, hy⟩ := nonempty_inter_closedPoints (Z := a ⁻¹' S)
    ⟨z, Set.mem_preimage.mpr (hzx.symm ▸ hx)⟩ (hS.preimage a.continuous)
  have hyc : IsClosed {y} := mem_closedPoints_iff.mp hy
  refine ⟨pointOfClosedPoint b y hyc ≫ a, ?_, ?_⟩
  · dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · let t : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
    exact ((pointOfClosedPoint b y hyc).comp_apply a t).symm ▸
      (pointOfClosedPoint_apply b y hyc t).symm ▸ hyS

private theorem exists_ring_lift_of_comap_eq {R S K : Type} [CommRing R] [CommRing S]
    [Field K] [IsAlgClosed K] (f : R →+* S) (hf : f.FiniteType) (e : R →+* K)
    {T : Set (PrimeSpectrum S)} (hT : Topology.IsConstructible T)
    (he : PrimeSpectrum.comap e (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.comap f '' T) :
    ∃ g : S →+* K, g.comp f = e ∧ PrimeSpectrum.comap g (IsLocalRing.closedPoint K) ∈ T := by
  let F := Spec.map (CommRingCat.ofHom f)
  let E := Spec.map (CommRingCat.ofHom e)
  let : LocallyOfFiniteType F := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hf
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  obtain ⟨P, hP, hPeq⟩ := he
  obtain ⟨C, hC, hPC⟩ := Set.mem_iUnion₂.mp hP
  have hCclosed : IsLocallyClosed C.toSet :=
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨q, hq, hqC⟩ := exists_scheme_lift_of_mem_range F E hCclosed ⟨P, hPC, hPeq⟩
  let g := Spec.preimage q
  have hq' : Spec.map g = q := Spec.map_preimage q
  refine ⟨g.hom, ?_, Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩⟩
  · change (CommRingCat.ofHom f ≫ g).hom = (CommRingCat.ofHom e).hom
    congr 1
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hq']
    exact hq
  · change (Spec.map g) (IsLocalRing.closedPoint K) ∈ C.toSet
    rwa [hq']

-- A constructible set whose integer equations define the formula in every algebraically closed field.

end

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1.Lang

open scoped BigOperators

private def frobDifference {H : Type*} [Group H] (F : H →* H) (g : H) : H :=
  g⁻¹ * F g

private theorem fixed_mul_inv_of_frobDifference_eq {H : Type*} [Group H]
    (F : H →* H) {g h : H} (he : frobDifference F g = frobDifference F h) :
    F (g * h⁻¹) = g * h⁻¹ := by
  have he' : F g = g * (h⁻¹ * F h) := by
    change F g = g * frobDifference F h
    rw [← he]
    simp [frobDifference]
  simp [map_mul, map_inv, he', mul_assoc]

private theorem frobDifference_fixed_mul {H : Type*} [Group H] (F : H →* H)
    {v : H} (hv : F v = v) (g : H) : frobDifference F (v * g) = frobDifference F g := by
  simp [frobDifference, mul_inv_rev, map_mul, hv, mul_assoc]

/-- Frobenius-fixed elements of the kernel conjugated by the representative `g`. -/
def fixedConjugateKernel {H A : Type*} [Group H] [Group A] {S : Subgroup H}
    (π : S →* A) (F : H →* H) (g : H) :=
  {u : π.ker // F (g * (u : H) * g⁻¹) = g * (u : H) * g⁻¹}

private noncomputable def frobDifferenceCosetFiberEquiv {H A : Type*} [Group H] [Group A]
    {S : Subgroup H} (π : S →* A) (F : H →* H)
    (hLangKer : ∀ (j : S) (a : π.ker), ∃ n : π.ker,
      (n : H) * (((j : H) * F (n : H) * (j : H)⁻¹))⁻¹ = (a : H))
    (g : H) (s c j : S) (hc : frobDifference F (g * (s : H)) = (c : H))
    (hj : π c = π j) :
    {n : π.ker // frobDifference F (g * (s : H) * (n : H)) = (j : H)} ≃
      fixedConjugateKernel π F g := by
  classical
  let a : π.ker := ⟨c * j⁻¹, by change π (c * j⁻¹) = 1; simp [hj]⟩
  let t := (hLangKer j a).choose
  have ht := (hLangKer j a).choose_spec
  change (t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹ = (c : H) * (j : H)⁻¹ at ht
  have htc : (t : H) * (j : H) * (F (t : H))⁻¹ = (c : H) := by
    calc
      _ = ((t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹) * (j : H) := by group
      _ = _ := by rw [ht]; group
  have htf : frobDifference F (g * (s : H) * (t : H)) = (j : H) := by
    calc
      _ = (t : H)⁻¹ * frobDifference F (g * (s : H)) * F (t : H) := by
        simp only [frobDifference, map_mul, mul_inv_rev]
        group
      _ = _ := by rw [hc, ← htc]; group
  have hπt : π (t : S) = 1 := t.property
  refine
    { toFun := fun n => ⟨⟨s * (n.1 : S) * (t : S)⁻¹ * s⁻¹, ?_⟩, ?_⟩
      invFun := fun u => ⟨⟨s⁻¹ * (u.1 : S) * s * (t : S), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hn : π (n.1 : S) = 1 := n.1.property
    change π (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) = 1
    simp [hn, hπt]
  · have hef := fixed_mul_inv_of_frobDifference_eq F (n.property.trans htf.symm)
    change F (g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹) =
      g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have he : g * ((s : H) * (n.1 : H) * (t : H)⁻¹ * (s : H)⁻¹) * g⁻¹ =
        g * (s : H) * (n.1 : H) * (g * (s : H) * (t : H))⁻¹ := by group
    rw [he]
    exact hef
  · have hu : π (u.1 : S) = 1 := u.1.property
    change π (s⁻¹ * (u.1 : S) * s * (t : S)) = 1
    simp [hu, hπt]
  · have hef := (frobDifference_fixed_mul F u.property (g * (s : H) * (t : H))).trans htf
    change frobDifference F (g * (s : H) * ↑(s⁻¹ * (u.1 : S) * s * (t : S))) = (j : H)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    convert hef using 2
    group
  · intro n
    apply Subtype.ext
    apply Subtype.ext
    change s⁻¹ * (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * s * (t : S) = (n.1 : S)
    group
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change s * (s⁻¹ * (u.1 : S) * s * (t : S)) * (t : S)⁻¹ * s⁻¹ = (u.1 : S)
    group

end OMA.KacQuasifree.H1.Lang

namespace OMA.KacQuasifree.H1

open MvPolynomial
open scoped BigOperators

/-- Recover a geometric point from a lift of a field-valued point to a coordinate ring. -/
private theorem exists_affinePoint_of_lift {K ι A : Type} [Field K] [CommRing A] [Algebra K A]
    {S : Set (ι → K)} (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    (φ : A →ₐ[K] AffineCoordinateRing S) (e : A →ₐ[K] K)
    (g : AffineCoordinateRing S →+* K) (hg : g.comp φ.toRingHom = e.toRingHom) :
    ∃ x ∈ S, ∀ f : MvPolynomial ι K, g (Ideal.Quotient.mkₐ K (vanishingIdeal K S) f) = eval x f := by
  let mk := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let x (i : ι) := g (mk (X i))
  have he : g.comp mk.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun hg (algebraMap K A c)
      change g (φ (algebraMap K A c)) = e (algebraMap K A c) at hc
      rw [φ.commutes, e.commutes] at hc
      change g (algebraMap K (AffineCoordinateRing S) c) = c at hc
      change g (mk (C c)) = eval x (C c)
      rw [eval_C, show mk (C c) = algebraMap K (AffineCoordinateRing S) c from mk.commutes c, hc]
    · intro i
      change x i = eval x (X i)
      exact (eval_X _).symm
  have heval (f : MvPolynomial ι K) : g (mk f) = eval x f := RingHom.congr_fun he f
  refine ⟨x, ?_, heval⟩
  obtain ⟨I, hI⟩ := hS
  rw [hI]
  intro f hf
  have hv : f ∈ vanishingIdeal K S := fun z hz => (hI ▸ hz : z ∈ zeroLocus K I) f hf
  have h0 : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  change eval x f = 0
  rw [← heval, h0, map_zero]

/-- An algebra generated by finitely many elements whose `q)-th powers
are linear combinations of those generators is module finite. The spanning
monomials have each exponent less than `q`. -/
theorem finite_of_pow_eq_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] {q : ℕ} (hq : 1 < q) (x : ι → A)
    (hx : Function.Surjective (aeval x : MvPolynomial ι R → A))
    (hpow : ∀ i, ∃ c : ι → R, x i ^ q = ∑ j, c j • x j) : Module.Finite R A := by
  classical
  let m (a : ι → ℕ) := ∏ i, x i ^ a i
  let E : Submodule R A := Submodule.span R (Set.range fun a : ι → Fin q => m fun i => a i)
  have hadd (a b : ι → ℕ) : m (a + b) = m a * m b := by
    simp only [m, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  let d (a : ι → ℕ) := ∑ i, a i
  have hdadd (a b : ι → ℕ) : d (a + b) = d a + d b := by
    simp only [d, Pi.add_apply, Finset.sum_add_distrib]
  let single (i : ι) (k : ℕ) := fun j : ι => if j = i then k else 0
  have hsingle (i : ι) (k : ℕ) : m (single i k) = x i ^ k := by
    calc
      m (single i k) = x i ^ single i k i := by
        apply Finset.prod_eq_single i
        · intro j _ hj
          simp [single, hj]
        · simp
      _ = _ := by simp [single]
  have hdsingle (i : ι) (k : ℕ) : d (single i k) = k := by
    simp [d, single]
  have hmem : ∀ a : ι → ℕ, m a ∈ E := by
    have aux (n : ℕ) : ∀ a : ι → ℕ, d a = n → m a ∈ E := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a ha
        by_cases h : ∀ i, a i < q
        · exact Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, rfl⟩
        · push Not at h
          obtain ⟨i, hi⟩ := h
          let b := a - single i q
          have hab : b + single i q = a := by
            ext j
            by_cases hj : j = i
            · subst j
              simp [b, single, Nat.sub_add_cancel hi]
            · simp [b, single, hj]
          have hb : n = d b + q := by rw [← ha, ← hab, hdadd, hdsingle]
          obtain ⟨c, hc⟩ := hpow i
          have hrewrite : m a = ∑ j, c j • m (b + single j 1) := by
            rw [← hab, hadd, hsingle, hc, Finset.mul_sum]
            simp only [hadd, hsingle, pow_one, Algebra.mul_smul_comm]
          rw [hrewrite]
          apply Submodule.sum_mem
          intro j _
          apply E.smul_mem
          apply ih (d (b + single j 1)) _ _ rfl
          rw [hdadd, hdsingle, hb]
          omega
    exact fun a => aux (d a) a rfl
  have htop : E = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨f, rfl⟩ := hx z
    induction f using MvPolynomial.induction_on' with
    | monomial a r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      apply E.smul_mem
      rw [Finsupp.prod_fintype]
      · exact hmem a
      · intro i
        exact pow_zero (x i)
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
  exact ⟨htop ▸ Submodule.fg_span (Set.finite_range _)⟩

private theorem injective_of_integral_endomorphism {A : Type} [CommRing A] [IsDomain A]
    (φ : A →+* A) (hφ : φ.IsIntegral) {d : ℕ} (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    Function.Injective φ := by
  let I := RingHom.ker φ
  let ψ := φ.kerLift
  let : Algebra (A ⧸ I) A := ψ.toAlgebra
  have : FaithfulSMul (A ⧸ I) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    φ.kerLift_injective
  have : Algebra.IsIntegral (A ⧸ I) A := ⟨hφ.kerLift⟩
  have hdim := integral_dimension (R := A ⧸ I) (S := A)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hnz : a ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hne
  have hq : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have ht := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hnz hq
  have he : (d : WithBot ℕ∞) + 1 = ((d + 1 : ℕ) : WithBot ℕ∞) := by norm_cast
  rw [← hdim, hd, he] at ht
  have hd' : d + 1 ≤ d := by exact_mod_cast ht
  omega

/-- A polynomial self-map of an irreducible affine algebraic set is surjective
if the `q)-th powers of its input coordinates are linear combinations of
its input coordinates with polynomial coefficients in the output coordinates. -/
theorem surjective_of_polynomial_pow_linear {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    (S : Set (ι → K)) (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    [(vanishingIdeal K S).IsPrime] {q : ℕ} (hq : 1 < q) (f : S → S)
    (P : ι → MvPolynomial ι K) (hP : ∀ (x : S) i, (f x).1 i = eval x.1 (P i))
    (B : ι → ι → MvPolynomial ι K)
    (hB : ∀ (x : S) i, x.1 i ^ q = ∑ j, eval (f x).1 (B i j) * x.1 j) :
    Function.Surjective f := by
  classical
  let I := vanishingIdeal K S
  let A := MvPolynomial ι K ⧸ I
  let mk := Ideal.Quotient.mkₐ K I
  let F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := bind₁ P
  have hF (x : S) (p : MvPolynomial ι K) : eval x.1 (F p) = eval (f x).1 p := by
    have he : (aeval x.1).comp F = aeval (f x).1 := by
      ext i
      simp only [AlgHom.comp_apply, F, bind₁_X_right, aeval_X]
      exact (hP x i).symm
    exact DFunLike.congr_fun he p
  have hzero (p : MvPolynomial ι K) : mk p = 0 ↔ ∀ x : S, eval x.1 p = 0 := by
    change Ideal.Quotient.mk I p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h x => h x.1 x.property, fun h _ hx => h ⟨_, hx⟩⟩
  let φ : A →ₐ[K] A := Ideal.Quotient.liftₐ I (mk.comp F) (by
    intro p hp
    change mk (F p) = 0
    exact (hzero _).mpr fun x => (hF x _).trans (hp (f x).1 (f x).property))
  have hφ (p : MvPolynomial ι K) : φ (mk p) = mk (F p) := rfl
  let x (i : ι) := mk (X i)
  have hfinite : φ.toRingHom.Finite := by
    unfold RingHom.Finite
    let : Algebra A A := φ.toRingHom.toAlgebra
    change @Module.Finite A A _ _ (Algebra.toModule)
    apply finite_of_pow_eq_sum hq x
    · let ev := MvPolynomial.eval₂Hom (algebraMap A A) x
      change Function.Surjective ev
      have hcomp : ev.comp (MvPolynomial.map (algebraMap K A)) = mk.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro k
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (C k)) = mk (C k)
          rw [map_C, eval₂Hom_C]
          change φ (algebraMap K A k) = mk (C k)
          rw [AlgHom.commutes]
          exact (mk.commutes k).symm
        · intro i
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (X i)) = mk (X i)
          rw [map_X, eval₂Hom_X']
      intro z
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) z
      exact ⟨MvPolynomial.map (algebraMap K A) p,
        (congrArg (fun g : MvPolynomial ι K →+* A => g p) hcomp).trans hp⟩
    · intro i
      refine ⟨fun j => mk (B i j), ?_⟩
      change mk (X i) ^ q = ∑ j, φ (mk (B i j)) * mk (X j)
      simp only [hφ, ← map_mul, ← map_sum, ← map_pow]
      rw [← sub_eq_zero, ← map_sub, hzero]
      intro t
      simpa only [map_sub, map_pow, map_sum, map_mul, eval_X, hF, sub_eq_zero] using hB t i
  have : IsDomain A := Ideal.Quotient.isDomain _
  have : Algebra.FiniteType K A := .of_surjective mk Ideal.Quotient.mk_surjective
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hinj := injective_of_integral_endomorphism φ.toRingHom hfinite.to_isIntegral hd
  intro y
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval y.1) (fun _ hp => hp y.1 y.property)
  obtain ⟨z, hz⟩ := hfinite.to_isIntegral.comap_surjective hinj
    (PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K))
  obtain ⟨g, hg, _⟩ := exists_ring_lift_of_comap_eq φ.toRingHom hfinite.finiteType
    e.toRingHom (T := Set.univ) Topology.IsConstructible.univ ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨a, ha, heval⟩ := exists_affinePoint_of_lift hS φ e g hg
  refine ⟨⟨a, ha⟩, Subtype.ext (funext fun i => ?_)⟩
  rw [hP, ← heval]
  change g (mk (P i)) = y.1 i
  have hi := RingHom.congr_fun hg (x i)
  change g (φ (mk (X i))) = aeval y.1 (X i) at hi
  rw [hφ] at hi
  change g (mk (bind₁ P (X i))) = aeval y.1 (X i) at hi
  rwa [bind₁_X_right, aeval_X] at hi

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial
open scoped BigOperators

/-- Coordinates for a matrix and its inverse. -/
abbrev MatrixPairIndices (n : ℕ) := Bool × (Fin n × Fin n)

def matrixPairEntries {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) : MatrixPairIndices n → K
  | (false, i, j) => (g : Matrix (Fin n) (Fin n) K) i j
  | (true, i, j) => g.inv i j

def matrixPairLocus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : Set (MatrixPairIndices n → K) :=
  Set.range fun g : G => matrixPairEntries g.1

private def pairMatrix {R : Type} {n : ℕ}
    (a : MatrixPairIndices n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  fun i j => a (b, i, j)

private noncomputable def pairVariables (K : Type) [Field K] (n : ℕ) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
  fun i j => X (b, i, j)

private theorem eval_pairVariables {K : Type} [Field K] {n : ℕ}
    (a : MatrixPairIndices n → K) (b : Bool) :
    (pairVariables K n b).map (eval a) = pairMatrix a b := by
  ext i j
  exact eval_X (b, i, j)

theorem matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : OMA.S_mo_289073.IsAlgebraicSubgroup K n G) :
    ∃ J : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K J := by
  classical
  obtain ⟨P, hP⟩ := hG
  let L := Set.range fun bi : MatrixPairIndices n =>
    (pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2
  let J := MvPolynomial.rename (fun i : Fin n × Fin n => (false, i)) '' P ∪ L
  refine ⟨Ideal.span J, ?_⟩
  rw [zeroLocus_span]
  ext a
  change a ∈ matrixPairLocus G ↔ ∀ p ∈ J, eval a p = 0
  have he (bi : MatrixPairIndices n) :
      eval a ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2) =
        (pairMatrix a bi.1 * pairMatrix a (!bi.1) - 1) bi.2.1 bi.2.2 := by
    change ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1).map (eval a))
      bi.2.1 bi.2.2 = _
    rw [Matrix.map_sub, Matrix.map_mul, eval_pairVariables, eval_pairVariables,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact fun _ _ => map_sub (eval a) _ _
  constructor
  · rintro ⟨g, rfl⟩ p (hp | hp)
    · obtain ⟨r, hr, rfl⟩ := hp
      exact (eval_rename _ _ _).trans ((hP g.1).mp g.2 r hr)
    · obtain ⟨⟨b, i, j⟩, rfl⟩ := hp
      rw [he]
      cases b
      · change (g.1.val * g.1.inv - 1) i j = 0
        rw [g.1.val_inv, sub_self]
        rfl
      · change (g.1.inv * g.1.val - 1) i j = 0
        rw [g.1.inv_val, sub_self]
        rfl
  · intro h
    have hm (b : Bool) : pairMatrix a b * pairMatrix a (!b) = 1 := by
      apply sub_eq_zero.mp
      apply Matrix.ext
      intro i j
      refine (he (b, i, j)).symm.trans ?_
      exact h _ (Or.inr ⟨(b, i, j), rfl⟩)
    let g : KacMatrixGroup K n := ⟨pairMatrix a false, pairMatrix a true, hm false, hm true⟩
    have hg : g ∈ G := (hP g).mpr fun p hp => by
      have hh := h _ (Or.inl ⟨p, hp, rfl⟩)
      rwa [eval_rename] at hh
    refine ⟨⟨g, hg⟩, funext fun ⟨b, i, j⟩ => ?_⟩
    cases b <;> rfl

private theorem matrix_mul_mul_apply_sum {K : Type*} [CommRing K] {n : ℕ}
    (L M R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * M * R) i j = ∑ a : Fin n × Fin n, L i a.1 * R a.2 j * M a.1 a.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem linear_matrixPair_sum {K : Type} [Field K] {n : ℕ} (a : MatrixPairIndices n → K)
    (b : Bool) (L R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * pairMatrix a b * R) i j =
      ∑ v : MatrixPairIndices n, (if v.1 = b then L i v.2.1 * R v.2.2 j else 0) * a v := by
  rw [Fintype.sum_prod_type]
  cases b <;> simp [Fintype.univ_bool, matrix_mul_mul_apply_sum, pairMatrix]

/-- Lang surjectivity for geometric matrix groups with a prime vanishing ideal.
The conjugating element can have arbitrary coordinates in the algebraic closure. -/
theorem lang_surjective_matrix_pair {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) [(vanishingIdeal K (matrixPairLocus G)).IsPrime]
    {q : ℕ} (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : KacMatrixGroup K n)
    (hJ : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    Function.Surjective fun g : G => (⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩ : G) := by
  classical
  let E (g : G) := matrixPairEntries g.1
  have hE : Function.Injective E := by
    intro g h he
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => congrFun he (false, i, j)
  let e : G ≃ matrixPairLocus G := Equiv.ofBijective
    (fun g => ⟨E g, ⟨g, rfl⟩⟩) ⟨fun _ _ h => hE (congrArg Subtype.val h),
      fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩
  let f (g : G) : G := ⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩
  let fk := e ∘ f ∘ e.symm
  let J := j.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Jinv := j.inv.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Q (b : Bool) := (pairVariables K n b).map fun z => z ^ q
  let P (bi : MatrixPairIndices n) :=
    (if bi.1 then J * Q false * Jinv * pairVariables K n true
      else pairVariables K n false * J * Q true * Jinv) bi.2.1 bi.2.2
  let B (bi t : MatrixPairIndices n) :=
    if t.1 = bi.1 then
      if bi.1 then Jinv bi.2.1 t.2.1 * (pairVariables K n false * J) t.2.2 bi.2.2
      else (Jinv * pairVariables K n true) bi.2.1 t.2.1 * J t.2.2 bi.2.2
    else 0
  suffices hh : Function.Surjective fk by
    intro g
    obtain ⟨a, ha⟩ := hh (e g)
    exact ⟨e.symm a, e.injective ha⟩
  refine surjective_of_polynomial_pow_linear _ hG hq fk P ?_ B ?_
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hQ (b : Bool) (h : KacMatrixGroup K n)
        (hh : pairMatrix (E g) b = (h : Matrix (Fin n) (Fin n) K)) :
        (Q b).map (eval (E g)) = (Matrix.GeneralLinearGroup.map F h : Matrix (Fin n) (Fin n) K) := by
      ext i' j'
      change eval (E g) (X (b, i', j') ^ q) = _
      rw [map_pow, eval_X, Matrix.GeneralLinearGroup.map_apply, hF]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) K => (M i' j') ^ q) hh
    have hJ0 : J.map (eval (E g)) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E g)) = j.inv := by
      ext
      apply eval_C
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    cases b
    · change _ = ((pairVariables K n false * J * Q true * Jinv).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ true g.1⁻¹ rfl]
      have hf : (f g).1 = g.1 * j * Matrix.GeneralLinearGroup.map F g.1⁻¹ * j⁻¹ := by
        simp only [f, map_inv, mul_inv_rev, inv_inv]; group
      exact congrArg (fun h : KacMatrixGroup K n => h.val i l) hf
    · change _ = ((J * Q false * Jinv * pairVariables K n true).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ false g.1 rfl]
      have hf : (f g).1⁻¹ = j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹ * g.1⁻¹ := by
        simp only [f, mul_inv_rev, inv_inv]
      exact congrArg (fun h : KacMatrixGroup K n => h.val i l) hf
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    change E g (b, i, l) ^ q = ∑ t, eval (E (f g)) (B (b, i, l) t) * E g t
    have hJ0 : J.map (eval (E (f g))) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E (f g))) = j.inv := by
      ext
      apply eval_C
    have hfb0 : (j⁻¹ * (f g).1⁻¹) * g.1 * j = Matrix.GeneralLinearGroup.map F g.1 := by
      simp only [f, mul_inv_rev, inv_inv]; group
    have hfb1 : j⁻¹ * g.1⁻¹ * ((f g).1 * j) = Matrix.GeneralLinearGroup.map F g.1⁻¹ := by
      simp only [f, mul_inv_rev, inv_inv, map_inv]; group
    cases b
    · have hL : (Jinv * pairVariables K n true).map (eval (E (f g))) =
          (↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ1, eval_pairVariables]
        rfl
      have heq : (E g (false, i, l)) ^ q =
          ((↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) * pairMatrix (E g) false * j.val) i l := by
        rw [← hF]
        exact (congrArg (fun h : KacMatrixGroup K n => h.val i l) hfb0).symm
      rw [heq, linear_matrixPair_sum (E g) false (j⁻¹ * (f g).1⁻¹).val j.val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp only [B, if_pos rfl, Bool.false_eq_true, if_false, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (false, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hL.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hJ0.symm)
      · simp [B]
    · have hR : (pairVariables K n false * J).map (eval (E (f g))) =
          (↑((f g).1 * j) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ0, eval_pairVariables]
        rfl
      have heq : (E g (true, i, l)) ^ q =
          (j.inv * pairMatrix (E g) true * ((f g).1 * j).val) i l := by
        rw [← hF]
        exact (congrArg (fun h : KacMatrixGroup K n => h.val i l) hfb1).symm
      rw [heq, linear_matrixPair_sum (E g) true j.inv ((f g).1 * j).val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp [B]
      · simp only [B, if_pos rfl, if_true, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (true, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hJ1.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hR.symm)

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open Function MulAction
open scoped BigOperators

/-- A finite family of periodic points has a common positive period. -/
theorem exists_pos_common_period {X I : Type*} [Finite I] (f : X → X) (x : I → X)
    (hx : ∀ i, x i ∈ periodicPts f) : ∃ m > 0, ∀ i, IsPeriodicPt f m (x i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let p i := minimalPeriod f (x i)
  refine ⟨∏ i, p i, Finset.prod_pos (fun i _ => minimalPeriod_pos_of_mem_periodicPts (hx i)), ?_⟩
  intro i
  exact (isPeriodicPt_minimalPeriod f (x i)).trans_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open Function MvPolynomial
open scoped IntermediateField

/-- Each element of an algebraic extension of the prime field has a
positive Frobenius period, computed in its finite simple extension. -/
theorem mem_periodicPts_frobenius_of_algebraic {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (x : K) : x ∈ periodicPts (frobenius K p) := by
  let L := (ZMod p)⟮x⟯
  let : FiniteDimensional (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) x)
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let m := Module.finrank (ZMod p) L
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card L = p ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  let a : L := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  refine mem_periodicPts.mpr ⟨m, hm, ?_⟩
  change (frobenius K p)^[m] x = x
  rw [← coe_iterateFrobenius, iterateFrobenius_def]
  have ha := FiniteField.pow_card a
  rw [hcard] at ha
  exact congrArg (fun y : L => (y : K)) ha

/-- A common power of Frobenius fixes all coefficients in any finite family
of polynomials over an algebraic extension of the prime field. -/
theorem exists_iterateFrobenius_fixes_polynomial_finset {K ι : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (S : Finset (MvPolynomial ι K)) :
    ∃ m > 0, ∀ P ∈ S, map (iterateFrobenius K p m) P = P := by
  classical
  let I := Σ P : S, P.1.support
  let a (i : I) := i.1.1.coeff i.2.1
  obtain ⟨m, hm, ha⟩ := exists_pos_common_period (frobenius K p) a
    (fun i => mem_periodicPts_frobenius_of_algebraic p (a i))
  refine ⟨m, hm, fun P hP => ?_⟩
  ext d
  rw [coeff_map]
  by_cases hd : d ∈ P.support
  · rw [coe_iterateFrobenius]
    exact ha ⟨⟨P, hP⟩, ⟨d, hd⟩⟩
  · rw [notMem_support_iff.mp hd, map_zero]

/-- The fixed field of a power map with exponent greater than one is finite,
since its elements are roots of a nonzero polynomial. -/
theorem finite_frobeniusFixedField {K : Type*} [Field K] {q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q) :
    Finite (F.eqLocusField (RingHom.id K)) := by
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  let : Finite {a : K // P.IsRoot a} := (Polynomial.finite_setOfPred_isRoot hp).to_subtype
  exact Finite.of_injective
    (fun a : F.eqLocusField (RingHom.id K) =>
      (⟨a.1, by
        have ha : F (a : K) = a := a.2
        rw [Polynomial.IsRoot.def, show P = Polynomial.X ^ q - Polynomial.X from rfl,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← hF]
        exact ha⟩ : {a : K // P.IsRoot a}))
    (fun _ _ h => Subtype.ext (congrArg (fun a : {a : K // P.IsRoot a} => a.1) h))

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial
open S_mo_289073

/-- The general linear group is irreducible in matrix-pair coordinates.
The ring of its polynomial functions embeds into the localization of the
polynomial ring in the matrix entries at the determinant. -/
theorem isPrime_vanishingIdeal_matrixPairLocus_top {K : Type} [Field K] [Infinite K]
    (n : ℕ) :
    (vanishingIdeal K (matrixPairLocus
      (⊤ : Subgroup (KacMatrixGroup K n)))).IsPrime := by
  let R := MvPolynomial (Fin n × Fin n) K
  let Xmat := Matrix.mvPolynomialX (Fin n) (Fin n) K
  let D := Xmat.det
  have hd : D ≠ 0 := Matrix.det_mvPolynomialX_ne_zero _ _
  let S := Localization.Away D
  let : IsDomain S := Localization.Away.isDomain hd
  let U : Matrix.GeneralLinearGroup (Fin n) S :=
    Matrix.GeneralLinearGroup.mk'' ((algebraMap R S).mapMatrix Xmat)
      (by rw [← RingHom.map_det]; exact IsLocalization.Away.algebraMap_isUnit D)
  let ent : MatrixPairIndices n → S := fun i =>
    (if i.1 then U.inv else U.val) i.2.1 i.2.2
  let φ : MvPolynomial (MatrixPairIndices n) K →+* S := eval₂Hom ((algebraMap R S).comp C) ent
  let ev (g : KacMatrixGroup K n) : R →+* K :=
    eval fun p => g.val p.1 p.2
  have evDet (g : KacMatrixGroup K n) : ev g D = g.val.det := by
    exact Matrix.eval_det_mvPolynomialX (Fin n) K (fun p => g.val p.1 p.2)
  let extEv (g : KacMatrixGroup K n) : S →+* K :=
    IsLocalization.Away.lift D (show IsUnit (ev g D) by
      rw [evDet]
      exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hext (g : KacMatrixGroup K n) (r : R) :
      extEv g (algebraMap R S r) = ev g r := IsLocalization.Away.lift_eq _ _ _
  have evalU (g : KacMatrixGroup K n) :
      Matrix.GeneralLinearGroup.map (extEv g) U = g := by
    apply Units.ext
    exact Matrix.ext fun i j => (hext g (X (i, j))).trans (eval_X _)
  have hcomp (g : KacMatrixGroup K n) :
      (extEv g).comp φ = eval (matrixPairEntries g) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change extEv g (φ (C a)) = eval (matrixPairEntries g) (C a)
      rw [show φ (C a) = algebraMap R S (C a) from eval₂Hom_C _ _ _]
      rw [hext, eval_C]
      exact (eval_C (f := matrixPairEntries g) a).symm
    · rintro ⟨b, i, j⟩
      change extEv g (φ (X (b, i, j))) = eval (matrixPairEntries g) (X (b, i, j))
      rw [eval_X]
      simp only [φ, eval₂Hom_X']
      cases b
      · exact congrArg (fun h : KacMatrixGroup K n => h.val i j) (evalU g)
      · exact congrArg (fun h : KacMatrixGroup K n => h.inv i j) (evalU g)
  suffices hker : vanishingIdeal K (matrixPairLocus
      (⊤ : Subgroup (KacMatrixGroup K n))) = RingHom.ker φ by
    rw [hker]
    exact RingHom.ker_isPrime _
  ext f
  constructor
  · intro hf
    obtain ⟨⟨r, d⟩, heq⟩ := IsLocalization.surj (Submonoid.powers D) (φ f)
    have ha (g : KacMatrixGroup K n) : ev g r = 0 := by
      have hz : extEv g (φ f) = 0 :=
        (DFunLike.congr_fun (hcomp g) f).trans (hf _ ⟨⟨g, Subgroup.mem_top _⟩, rfl⟩)
      have he := congrArg (extEv g) heq
      rw [← hext]
      simpa only [map_mul, hz, zero_mul] using he.symm
    have hmul : D * r = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_zero]
      by_cases h : eval x D = 0
      · rw [h, zero_mul]
      · let M : Matrix (Fin n) (Fin n) K := fun i j => x (i, j)
        have hdet : M.det ≠ 0 :=
          (Matrix.eval_det_mvPolynomialX (Fin n) K x) ▸ h
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
        have hx : (fun p : Fin n × Fin n => g.val p.1 p.2) = x := by
          funext ⟨i, j⟩
          rfl
        have hr : eval x r = 0 := by simpa only [ev, hx] using ha g
        rw [hr, mul_zero]
    have hr : r = 0 := (mul_eq_zero.mp hmul).resolve_left hd
    have hunit : IsUnit (algebraMap R S (d : R)) := IsLocalization.map_units S d
    change φ f = 0
    obtain ⟨u, hu⟩ := hunit
    rw [hr, map_zero, ← hu] at heq
    have htt := congrArg (fun z : S => z * u.inv) heq
    simpa [mul_assoc] using htt
  · intro hf
    change φ f = 0 at hf
    rintro _ ⟨g, rfl⟩
    change eval (matrixPairEntries g.1) f = 0
    rw [← hcomp g.1]
    change extEv g.1 (φ f) = 0
    rw [hf, map_zero]

/-- An inner Frobenius twist is conjugate to ordinary Frobenius on the
ambient general linear group and on both coordinate representations. -/
theorem exists_basis_change_of_inner_frobenius {K : Type} [Field K] [IsAlgClosed K]
    {n q : ℕ} (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : KacMatrixGroup K n) :
    ∃ P : KacMatrixGroup K n,
      (∀ g : KacMatrixGroup K n,
        j * Matrix.GeneralLinearGroup.map F (P * g * P⁻¹) * j⁻¹ =
          P * Matrix.GeneralLinearGroup.map F g * P⁻¹) ∧
      ∀ (dual : Bool) (v : Fin n → K),
        coordinateAction dual j (F ∘ coordinateAction dual P v) =
          coordinateAction dual P (F ∘ v) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : (vanishingIdeal K (matrixPairLocus G)).IsPrime :=
    isPrime_vanishingIdeal_matrixPairLocus_top n
  have hG : IsAlgebraicSubgroup K n G := ⟨∅, fun g => by simp [G]⟩
  let L := lang_surjective_matrix_pair G (matrixPairLocus_isAlgebraic hG)
    hq F hF 1 (fun _ _ => Subgroup.mem_top _)
  obtain ⟨P₀, hP₀⟩ := L (⟨j, Subgroup.mem_top _⟩ : G)
  let P := P₀.1
  have hj : P = j * Matrix.GeneralLinearGroup.map F P := by
    have h := congrArg Subtype.val hP₀
    change P * (1 * Matrix.GeneralLinearGroup.map F P * 1⁻¹)⁻¹ = j at h
    rw [one_mul, inv_one, mul_one] at h
    exact eq_mul_of_mul_inv_eq h
  have hmap (dual : Bool) (v : Fin n → K) :
      F ∘ coordinateAction dual P v =
        coordinateAction dual (Matrix.GeneralLinearGroup.map F P) (F ∘ v) := by
    funext i
    cases dual
    · exact F.map_mulVec P.val v i
    · change F (P.inv.transpose.mulVec v i) =
        ((Matrix.GeneralLinearGroup.map F P).inv.transpose.mulVec (F ∘ v)) i
      exact F.map_mulVec P.inv.transpose v i
  refine ⟨P, ?_, fun dual v => ?_⟩
  · intro g
    rw [map_mul, map_mul, map_inv]
    change j * (Matrix.GeneralLinearGroup.map F P * Matrix.GeneralLinearGroup.map F g *
      (Matrix.GeneralLinearGroup.map F P)⁻¹) * j⁻¹ = _
    calc
      _ = (j * Matrix.GeneralLinearGroup.map F P) * Matrix.GeneralLinearGroup.map F g *
          (j * Matrix.GeneralLinearGroup.map F P)⁻¹ := by group
      _ = _ := by rw [← hj]
  · rw [hmap, ← (coordinateAction_one_mul dual).2, ← hj]

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- Polynomial evaluation preserves rational coordinates when its coefficients are fixed. -/
private theorem fixed_eval_of_fixed_coefficients {K ι : Type} [Field K]
    (F : K →+* K) {x : ι → K} (hx : F ∘ x = x) {P : MvPolynomial ι K}
    (hP : map F P = P) : F (eval x P) = eval x P := by
  have h := hom_eval₂ P (RingHom.id K) F x
  rw [RingHom.comp_id, ← Function.comp_def, hx] at h
  change F (eval x P) = eval₂ F x P at h
  rw [← eval_map, hP] at h
  exact h

/-- Each positive power of Frobenius fixes a field of the expected size. -/
theorem natCard_iterateFrobenius_fixedField {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {j : ℕ} (hj : 0 < j) :
    Nat.card ((iterateFrobenius K p j).eqLocusField (RingHom.id K)) = p ^ j := by
  let P : Polynomial K := Polynomial.X ^ p ^ j - Polynomial.X
  have hp := (Fact.out : p.Prime)
  have hdeg : P.natDegree = p ^ j :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hj.ne' hp.one_lt
  have hsep : P.Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hj.ne')
  have he : ((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K) = P.rootSet K := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero K hj.ne' hp.one_lt)]
    change (iterateFrobenius K p j) x = x ↔ P.eval x = 0
    rw [show P = Polynomial.X ^ p ^ j - Polynomial.X from rfl, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact Iff.rfl
  change Nat.card (↥((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K)) = _
  rw [he, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep ?_, hdeg]
  exact IsAlgClosed.splits _

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial FirstOrder FirstOrder.Language FirstOrder.Ring S_mo_289073

private theorem finite_fixed_affine_points {K ι : Type} [Field K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (S : Set (ι → K)) {j : ℕ} (hj : 0 < j) :
    Finite {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} := by
  let F := iterateFrobenius K p j
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne')
    (iterateFrobenius_def p j)
  exact Finite.of_injective (fun x i => (⟨x.1 i, congrFun x.2.2 i⟩ : E))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

/-- The lower estimate needed for a positive-dimensional principal open of an
irreducible affine variety over the algebraic closure of the prime field. -/
def PrimeOpenPointLowerBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {n d : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
    P.IsPrime → f ∉ P → 0 < d → (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) →
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ d ≤ C * Nat.card {x : Fin n → K //
        (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ iterateFrobenius K p j ∘ x = x}

end OMA.KacQuasifree.H1

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L503
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

noncomputable def rationalSubst {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {m : ℕ} (f : MvPolynomial (Fin m) R) (a : Fin m → S) (b : S) : S :=
  ∑ e ∈ f.support,
    algebraMap R S (f.coeff e) * b ^ (f.totalDegree - e.sum fun _ n ↦ n) *
      ∏ i : Fin m, a i ^ e i

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L510
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

theorem aeval_rationalSubst {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : Type*}
    {m : ℕ} (f : MvPolynomial (Fin m) K) (a : Fin m → MvPolynomial σ K) (b : MvPolynomial σ K)
    (v : σ → L) (hb : aeval v b ≠ 0) :
    aeval v (rationalSubst f a b) =
      (aeval v b) ^ f.totalDegree * aeval (fun i ↦ aeval v (a i) / aeval v b) f := by
  rw [rationalSubst, map_sum,
    show aeval (fun i ↦ aeval v (a i) / aeval v b) f =
      ∑ e ∈ f.support, algebraMap K L (f.coeff e) *
        ∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i by rw [aeval_def, eval₂_eq']]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e.sum (fun _ n ↦ n) ≤ f.totalDegree := le_totalDegree he
  simp only [map_mul, map_pow, map_prod, algebraMap_eq, aeval_C]
  have hdiv : (∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i) =
      (∏ i : Fin m, aeval v (a i) ^ e i) / (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hpow : (aeval v b) ^ f.totalDegree =
      (aeval v b) ^ (f.totalDegree - e.sum fun _ n ↦ n) * (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hbe : (aeval v b) ^ (e.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hb
  rw [hdiv, hpow]; field_simp [hbe]

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L708
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

private lemma aeval_quotient_X {K : Type*} [Field K] {m : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin m) K) :
    aeval (fun i ↦ algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
      (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (X i))) f =
      algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
        (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, show C c = algebraMap K _ c from rfl, Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K ⧸ 𝔭) _]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L723
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

private lemma exists_hypersurface_forward_map {K : Type} [Field K] [IsAlgClosed K]
    {m : ℕ} {𝔭 : Ideal (MvPolynomial (Fin m) K)} [𝔭.IsPrime]
    {s : ℕ}
    (htr : Algebra.trdeg K (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) = (s : Cardinal)) :
    ∃ (tf : Fin s → FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (y : FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (H : MvPolynomial (Option (Fin s)) K)
      (a : Fin m → MvPolynomial (Option (Fin s)) K)
      (b : MvPolynomial (Fin s) K),
      Irreducible H ∧
      aeval (Option.elim' y tf) (rename Option.some b) ≠ 0 ∧
      (∀ f : MvPolynomial (Option (Fin s)) K, aeval (Option.elim' y tf) f = 0 ↔ H ∣ f) ∧
      (∀ i : Fin m, aeval (Option.elim' y tf) (a i) /
        aeval (Option.elim' y tf) (rename Option.some b) =
        algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭) _ (Ideal.Quotient.mk 𝔭 (X i))) := by
  classical
  let A := MvPolynomial (Fin m) K ⧸ 𝔭
  let L := FractionRing A
  have : Algebra.EssFiniteType K A := inferInstance
  have : Algebra.EssFiniteType A L :=
    Algebra.EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors A)
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.comp K A L
  obtain ⟨t, ht_tb, ht_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have hcard : t.card = s := by
    have h := ht_tb.cardinalMk_eq_trdeg.trans htr
    rw [Cardinal.mk_fintype, Fintype.card_coe] at h
    exact_mod_cast h
  let xL : Fin m → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  let e_t : t ≃ Fin s := t.equivFin.trans (finCongr hcard)
  let tf : Fin s → L := fun l ↦ (e_t.symm l : L)
  have hrange_tf : Set.range tf = (t : Set L) := by
    ext x; simp only [Set.mem_range, tf, Finset.mem_coe]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_t.symm l).2, fun hx ↦ ⟨e_t ⟨x, hx⟩, by simp⟩⟩
  have htf_indep : AlgebraicIndependent K tf := ht_tb.1.comp e_t.symm e_t.symm.injective
  let Rring := Algebra.adjoin K (Set.range tf)
  let Efield := IntermediateField.adjoin K (Set.range tf)
  have hE_eq_t : Efield = IntermediateField.adjoin K (t : Set L) := by simp only [Efield, hrange_tf]
  have : Algebra.IsAlgebraic Efield L := by
    have h1 := ht_tb.isAlgebraic_field
    rwa [show Set.range ((↑) : t → L) = Set.range tf by
      rw [hrange_tf]; exact Subtype.range_coe_subtype] at h1
  have : Algebra.EssFiniteType Efield L := Algebra.EssFiniteType.of_comp K Efield L
  have : Module.Finite Efield L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable Efield L := by rwa [hE_eq_t]
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element Efield L
  have : IsIntegrallyClosed Rring := IsIntegrallyClosed.of_equiv htf_indep.aevalEquiv.toRingEquiv
  have : IsFractionRing Rring Efield := inferInstance
  obtain ⟨⟨m₀, hm₀⟩, hy_int⟩ :=
    (Algebra.IsIntegral.isIntegral (R := Efield) α).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors Rring) α
  set y : L := (⟨m₀, hm₀⟩ : nonZeroDivisors Rring) • α
  have hm₀_ne : (m₀ : L) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hm₀ (Subtype.ext h0)
  have hy_top : IntermediateField.adjoin Efield {y} = ⊤ := by
    rw [eq_top_iff, ← hα_top, IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz
    have hm₀_E : (m₀ : L) ∈ Efield := IntermediateField.algebra_adjoin_le_adjoin K _ m₀.2
    have hz_eq : z = (algebraMap Efield L ⟨m₀.1, hm₀_E⟩)⁻¹ * y := by
      rw [hz]; change α = (m₀.1)⁻¹ * (m₀.1 * α); rw [inv_mul_cancel_left₀ hm₀_ne]
    rw [hz_eq]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
  let eqR : MvPolynomial (Fin s) K ≃ₐ[K] Rring := htf_indep.aevalEquiv
  let pR : Polynomial Rring := minpoly Rring y
  have hpR_irr : Irreducible pR := minpoly.irreducible hy_int
  let H_poly : Polynomial (MvPolynomial (Fin s) K) := pR.map eqR.symm.toRingHom
  let H : MvPolynomial (Option (Fin s)) K := (optionEquivLeft K (Fin s)).symm H_poly
  have hH_opt : optionEquivLeft K (Fin s) H = H_poly :=
    (optionEquivLeft K (Fin s)).apply_symm_apply _
  have hH_irr : Irreducible (optionEquivLeft K (Fin s) H) := by
    rw [hH_opt]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv eqR.symm).toMulEquiv).mpr hpR_irr
  let vL : Option (Fin s) → L := Option.elim' y tf
  have haeval_eq : ∀ f : MvPolynomial (Option (Fin s)) K,
      aeval vL f =
        Polynomial.aeval y ((optionEquivLeft K (Fin s) f).map eqR.toRingHom) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C, optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K L c = algebraMap Rring L (eqR (C c))
      rw [show C c = algebraMap K _ c from rfl, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply K Rring L]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      cases i with
      | none => simp [map_mul, hp, optionEquivLeft_X_none, vL]
      | some l =>
        simp only [map_mul, hp, optionEquivLeft_X_some, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.aeval_C, aeval_X, vL, Option.elim'_some]
        congr 1; have h := htf_indep.algebraMap_aevalEquiv (X l); rw [aeval_X] at h; exact h.symm
  have hcomp_LR : eqR.symm.toRingHom.comp eqR.toRingHom = RingHom.id (MvPolynomial (Fin s) K) :=
    RingHom.ext fun z ↦ eqR.symm_apply_apply z
  have hcomp_RL : eqR.toRingHom.comp eqR.symm.toRingHom = RingHom.id Rring :=
    RingHom.ext fun z ↦ eqR.apply_symm_apply z
  have hdvd_iff : ∀ f : MvPolynomial (Option (Fin s)) K, aeval vL f = 0 ↔ H ∣ f := fun f ↦ by
    rw [haeval_eq f, minpoly.isIntegrallyClosed_dvd_iff hy_int]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(optionEquivLeft K (Fin s)).symm (q.map eqR.symm.toRingHom), ?_⟩
      apply (optionEquivLeft K (Fin s)).injective
      rw [map_mul, hH_opt, (optionEquivLeft K (Fin s)).apply_symm_apply, ← Polynomial.map_mul,
        ← hq, Polynomial.map_map, hcomp_LR, Polynomial.map_id]
    · rintro ⟨q, rfl⟩
      refine ⟨(optionEquivLeft K (Fin s) q).map eqR.toRingHom, ?_⟩
      rw [map_mul, hH_opt, Polynomial.map_mul, Polynomial.map_map, hcomp_RL, Polynomial.map_id]
  have hH_irreducible : Irreducible H :=
    (MulEquiv.irreducible_iff (optionEquivLeft K (Fin s)).toMulEquiv).mp hH_irr
  have hren_vL : ∀ p : MvPolynomial (Fin s) K, aeval vL (rename Option.some p) = aeval tf p :=
    fun p ↦ by rw [aeval_rename]; rfl
  have hclear_i : ∀ i : Fin m, ∃ (ai : MvPolynomial (Option (Fin s)) K)
      (bi : MvPolynomial (Fin s) K), bi ≠ 0 ∧ aeval vL ai = aeval tf bi * xL i := fun i ↦ by
    have hmem : xL i ∈ Algebra.adjoin Efield ({y} : Set L) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hy_top]; trivial
    obtain ⟨gE, hgE⟩ := (Algebra.adjoin_singleton_eq_range_aeval Efield y).symm ▸ hmem
    let gR := IsLocalization.integerNormalization (nonZeroDivisors Rring) gE
    obtain ⟨bR, hbR, hbRmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Rring) gE
    have hbR_ne := nonZeroDivisors.ne_zero hbR
    have hgR : Polynomial.C (algebraMap Rring Efield bR) * gE = gR.map (algebraMap Rring Efield) := by
      rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
      exact hbRmap.symm
    let bi : MvPolynomial (Fin s) K := eqR.symm bR
    let ai : MvPolynomial (Option (Fin s)) K :=
      (optionEquivLeft K (Fin s)).symm (gR.map eqR.symm.toRingHom)
    refine ⟨ai, bi, fun h0 ↦ hbR_ne (eqR.symm.injective (by simpa [bi] using h0)), ?_⟩
    rw [haeval_eq ai, (optionEquivLeft K (Fin s)).apply_symm_apply, Polynomial.map_map,
      hcomp_RL, Polynomial.map_id, ← Polynomial.aeval_map_algebraMap Efield y gR, ← hgR,
      map_mul, Polynomial.aeval_C, show Polynomial.aeval y gE = xL i from hgE,
      ← IsScalarTower.algebraMap_apply Rring Efield L]
    congr 1; simpa [bi, eqR] using htf_indep.algebraMap_aevalEquiv bi
  choose a0 b0 hb0_ne ha0_eq using hclear_i
  let b : MvPolynomial (Fin s) K := ∏ i : Fin m, b0 i
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0_ne i
  let a : Fin m → MvPolynomial (Option (Fin s)) K := fun i ↦
    a0 i * rename Option.some (∏ j ∈ Finset.univ.erase i, b0 j)
  have hb_vL_ne : aeval vL (rename Option.some b) ≠ 0 := by
    rw [hren_vL]
    exact fun h0 ↦
      hb_ne ((algebraicIndependent_iff_injective_aeval.mp htf_indep) (by simpa using h0))
  have ha_div_b : ∀ i : Fin m, aeval vL (a i) / aeval vL (rename Option.some b) = xL i := fun i ↦ by
    rw [div_eq_iff hb_vL_ne]
    have hsplit : b = b0 i * ∏ j ∈ Finset.univ.erase i, b0 j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [a, map_mul, hren_vL, hsplit, ha0_eq i]; ring
  exact ⟨tf, y, H, a, b, hH_irreducible, hb_vL_ne, hdvd_iff, ha_div_b⟩

end MvPolynomial
end

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- Every affine prime principal open contains the image of a principal open of
an irreducible hypersurface of the same dimension, via an injective rational map. -/
theorem exists_hypersurface_chart_of_prime_open
    {K : Type} [Field K] [IsAlgClosed K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (f : MvPolynomial (Fin n) K) (hf : f ∉ I)
    (hs : Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K ⧸ I)) = (s : Cardinal)) :
    ∃ (H r : MvPolynomial (Option (Fin s)) K)
      (a : Fin n → MvPolynomial (Option (Fin s)) K) (b : MvPolynomial (Fin s) K),
      Irreducible H ∧ r ∉ Ideal.span {H} ∧
      (∀ z, eval z H = 0 → eval z r ≠ 0 →
        eval (z ∘ Option.some) b ≠ 0 ∧
        (fun i => eval z (a i) / eval (z ∘ Option.some) b) ∈ zeroLocus K I ∧
        eval (fun i => eval z (a i) / eval (z ∘ Option.some) b) f ≠ 0) ∧
      Set.InjOn (fun (z : Option (Fin s) → K) (i : Fin n) =>
        eval z (a i) / eval (z ∘ Option.some) b) {z | eval z H = 0 ∧ eval z r ≠ 0} := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let L := FractionRing A
  obtain ⟨t, y, H, a, b, hH, hbl, hker, hparams⟩ :=
    exists_hypersurface_forward_map (𝔭 := I) hs
  let zL : Option (Fin s) → L := Option.elim' y t
  let xL (i : Fin n) : L := algebraMap A L (Ideal.Quotient.mk I (X i))
  let b' := rename Option.some b
  let sub (u : MvPolynomial (Fin n) K) := rationalSubst u a b'
  have hsub (u : MvPolynomial (Fin n) K) :
      aeval zL (sub u) = aeval zL b' ^ u.totalDegree * aeval xL u := by
    rw [aeval_rationalSubst u a b' zL hbl]
    simp only [show (fun i => aeval zL (a i) / aeval zL b') = xL from funext hparams]
  have hne (u : MvPolynomial (Fin n) K) (hu : u ∉ I) : aeval zL (sub u) ≠ 0 := by
    rw [hsub, aeval_quotient_X I]
    refine mul_ne_zero (pow_ne_zero _ hbl) (fun h => hu (Ideal.Quotient.eq_zero_iff_mem.mp ?_))
    exact IsFractionRing.injective A L (h.trans (map_zero _).symm)
  have hfrac (j : Option (Fin s)) :
      ∃ c d : MvPolynomial (Fin n) K, d ∉ I ∧ aeval xL c = zL j * aeval xL d := by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) (zL j)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective den
    refine ⟨c, d, fun hmem => nonZeroDivisors.ne_zero hden (hd ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem), ?_⟩
    rw [aeval_quotient_X I, aeval_quotient_X I, hd, h]
  choose c d hd hc using hfrac
  let r := b' * sub f * ∏ j, sub (d j)
  have hr : r ∉ Ideal.span {H} := by
    intro h
    have hz := (hker r).mpr (Ideal.mem_span_singleton.mp h)
    rw [show r = b' * sub f * ∏ j, sub (d j) from rfl, map_mul, map_mul, map_prod] at hz
    exact (mul_ne_zero (mul_ne_zero hbl (hne f hf))
      (Finset.prod_ne_zero_iff.mpr fun j _ => hne (d j) (hd j))) hz
  let F (z : Option (Fin s) → K) (i : Fin n) := eval z (a i) / eval (z ∘ Option.some) b
  have hsub_zero (z : Option (Fin s) → K) (hz : eval z H = 0)
      (u : MvPolynomial (Option (Fin s)) K) (hu : aeval zL u = 0) : eval z u = 0 := by
    obtain ⟨v, rfl⟩ := (hker u).mp hu
    rw [map_mul, hz, zero_mul]
  have hr_parts (z : Option (Fin s) → K) (hz : eval z r ≠ 0) :
      eval z b' ≠ 0 ∧ eval z (sub f) ≠ 0 ∧ ∀ j, eval z (sub (d j)) ≠ 0 := by
    change eval z (b' * sub f * ∏ j, sub (d j)) ≠ 0 at hz
    simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hsub_eval (z : Option (Fin s) → K) (hz : eval z b' ≠ 0) (u : MvPolynomial (Fin n) K) :
      eval z (sub u) = eval z b' ^ u.totalDegree * eval (F z) u := by
    have h := aeval_rationalSubst u a b' z hz
    simp only [aeval_eq_eval, b', eval_rename, F] at h ⊢
    exact h
  have hinv (z : Option (Fin s) → K) (hH : eval z H = 0) (hr : eval z r ≠ 0) (j : Option (Fin s)) :
      z j = eval (F z) (c j) / eval (F z) (d j) := by
    obtain ⟨hbz, _, hdz⟩ := hr_parts z hr
    have hd' : eval (F z) (d j) ≠ 0 := right_ne_zero_of_mul (hsub_eval z hbz (d j) ▸ hdz j)
    let u := b' ^ (d j).totalDegree * sub (c j) - X j * b' ^ (c j).totalDegree * sub (d j)
    have hu : aeval zL u = 0 := by
      simp only [u, map_sub, map_mul, map_pow, aeval_X, hsub, hc j]
      ring
    have hz := hsub_zero z hH u hu
    have hb' : (eval z b') ^ ((d j).totalDegree + (c j).totalDegree) ≠ 0 := pow_ne_zero _ hbz
    simp only [u, map_sub, map_mul, map_pow, eval_X, hsub_eval z hbz] at hz
    apply (eq_div_iff hd').mpr
    apply mul_left_cancel₀ hb'
    rw [pow_add]
    linear_combination -hz
  refine ⟨H, r, a, b, hH, hr, ?_, ?_⟩
  · intro z hz hzr
    obtain ⟨hbz, hfz, _⟩ := hr_parts z hzr
    refine ⟨by simpa only [b', eval_rename] using hbz, ?_, ?_⟩
    · intro u hu
      have hu' : aeval zL (sub u) = 0 := by
        rw [hsub, aeval_quotient_X I, Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero, mul_zero]
      have hz' := hsub_zero z hz (sub u) hu'
      rw [hsub_eval z hbz] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ hbz)
    · exact right_ne_zero_of_mul (hsub_eval z hbz f ▸ hfz)
  · intro z hz w hw h
    funext j
    rw [hinv z hz.1 hz.2, hinv w hw.1 hw.2]
    change F z = F w at h
    rw [h]

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- Weak Lang–Weil for principal opens of irreducible hypersurfaces. -/
def HypersurfacePointLowerBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {s : ℕ} (H R : MvPolynomial (Option (Fin s)) K), Irreducible H →
    R ∉ Ideal.span {H} → 0 < s →
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ s ≤ C * Nat.card {z : Option (Fin s) → K //
        (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z}

private theorem iterateFrobenius_map_polynomial_of_dvd
    {K ι : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {a j : ℕ} (haj : a ∣ j)
    {P : MvPolynomial ι K} (hP : map (iterateFrobenius K p a) P = P) :
    map (iterateFrobenius K p j) P = P := by
  ext e
  rw [coeff_map]
  have he := congrArg (coeff e) hP
  rw [coeff_map, coe_iterateFrobenius] at he
  rw [coe_iterateFrobenius]
  exact (show Function.IsPeriodicPt (frobenius K p) a (P.coeff e) from he).trans_dvd haj

/-- Transport points from the hypersurface principal open into the affine chart. -/
theorem primeOpenPointLowerBound_of_hypersurfacePointLowerBound
    {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : HypersurfacePointLowerBound K p) :
    PrimeOpenPointLowerBound K p := by
  classical
  intro n d I f hI hf hd hdI
  let : I.IsPrime := hI
  let A := MvPolynomial (Fin n) K ⧸ I
  let L := FractionRing A
  obtain ⟨s, hs, htrA⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hds : d ≤ s := by rw [hs] at hdI; exact_mod_cast hdI
  have htr : Algebra.trdeg K L = (s : Cardinal) := by
    let : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic L L)
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K A
    exact hS.algebraMap_comp (A := L) |>.cardinalMk_eq_trdeg.symm.trans
      (hS.cardinalMk_eq_trdeg.trans htrA)
  obtain ⟨H, r, a, b, hH, hr, hchart, hinj⟩ := exists_hypersurface_chart_of_prime_open I f hf htr
  obtain ⟨C, t, B, hC, ht, hlo⟩ := hLower H r hH hr (hd.trans_le hds)
  let b' := rename Option.some b
  let polys : Finset (MvPolynomial (Option (Fin s)) K) := insert b' (Finset.univ.image a)
  obtain ⟨u, hu, hfix⟩ := exists_iterateFrobenius_fixes_polynomial_finset p polys
  refine ⟨C, t * u, B, hC, Nat.mul_pos ht hu, fun j hB hj hjtu => ?_⟩
  have hjt : t ∣ j := (dvd_mul_right t u).trans hjtu
  have hju : u ∣ j := (dvd_mul_left u t).trans hjtu
  let F := iterateFrobenius K p j
  let Good := {z : Option (Fin s) → K // (eval z H = 0 ∧ eval z r ≠ 0) ∧ F ∘ z = z}
  let Target := {x : Fin n → K // (x ∈ zeroLocus K I ∧ eval x f ≠ 0) ∧ F ∘ x = x}
  let : Finite Target := finite_fixed_affine_points p _ hj
  let g (z : Good) : Target := by
    have hz := hchart z.1 z.2.1.1 z.2.1.2
    refine ⟨fun i => eval z.1 (a i) / eval (z.1 ∘ Option.some) b, hz.2, ?_⟩
    funext i
    change F (eval z.1 (a i) / eval (z.1 ∘ Option.some) b) = _
    rw [map_div₀]
    have hi := fixed_eval_of_fixed_coefficients F z.2.2 (iterateFrobenius_map_polynomial_of_dvd p hju
      (hfix (a i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))))
    have hb := fixed_eval_of_fixed_coefficients F z.2.2 (iterateFrobenius_map_polynomial_of_dvd p hju
      (hfix b' (Finset.mem_insert_self _ _)))
    rw [show b' = rename Option.some b from rfl, eval_rename] at hb
    rw [hi, hb]
  have hg : Nat.card Good ≤ Nat.card Target := Nat.card_le_card_of_injective g
    fun z w h => Subtype.ext (hinj z.2.1 w.2.1 (congrArg Subtype.val h))
  exact (Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) hds).trans
    ((hlo j hB hj hjt).trans (Nat.mul_le_mul_left _ hg))

end OMA.KacQuasifree.H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-361229.R1.H2.R1.H2.lean
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section

/-!
# Elementary plane-curve point bounds over square finite fields

The source uses Stepanov's method and Galois resolvents. The square-field
specialization uses ordinary vanishing of the auxiliary polynomial.
-/

-- Source: StacksFrontier/RingTheory/Polynomial/BivariateWeightedDegree.lean
section CurveSource01
/-!
# Weighted degree of bivariate polynomials

For `g ∈ R[X][Y]` and weights `1` on `X` and `w` on `Y`, we say `g` has *weighted degree at most
`n`* if `deg (coeff_j g) + w j ≤ n` for every `j` with `coeff_j g ≠ 0`. This filtration is closed
under sums, products and powers, and reduction modulo a polynomial `Ψ` monic in `Y`
does not increase it when `Ψ` itself has weighted degree `w · deg_Y Ψ`.

## Main definitions

* `Polynomial.Bivariate.WeightedDegreeLE`: the predicate of having weighted degree at most `n`.
* `Polynomial.Bivariate.monomialXY`: the monomial `Xⁱ Yʲ` of `R[X][Y]`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.mul`: weighted degrees add under multiplication.
* `Polynomial.Bivariate.WeightedDegreeLE.modByMonic`: reduction modulo a monic `Ψ` of weighted
  degree `w · deg_Y Ψ` preserves weighted degree.
* `Polynomial.Bivariate.mem_span_monomialXY_of_natDegree_lt`: a polynomial of `Y`-degree `< m`
  all of whose coefficients have degree `≤ N` lies in the span of the `m (N + 1)` monomials
  `Xⁱ Yʲ`, `i ≤ N`, `j < m`.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `g` has weighted degree at most `n` for the weights `1` on `X` and `w` on `Y`. -/
def WeightedDegreeLE (w n : ℕ) (g : R[X][Y]) : Prop :=
  ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n

namespace WeightedDegreeLE

variable {w n n' : ℕ} {g h : R[X][Y]}

/-- The zero polynomial has weighted degree at most `n`. -/
theorem zero : WeightedDegreeLE w n (0 : R[X][Y]) := fun j hj => absurd (by simp) hj

/-- Weighted degree at most `n` implies weighted degree at most `n'` for `n ≤ n'`. -/
theorem mono (hg : WeightedDegreeLE w n g) (hn : n ≤ n') : WeightedDegreeLE w n' g :=
  fun j hj => (hg j hj).trans hn

/-- A sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem add (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g + h) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hgj : g.coeff j = 0
  · rw [hgj, zero_add] at hj ⊢; exact hh j hj
  by_cases hhj : h.coeff j = 0
  · rw [hhj, add_zero] at hj ⊢; exact hg j hj
  have := natDegree_add_le (g.coeff j) (h.coeff j)
  have h1 := hg j hgj
  have h2 := hh j hhj
  omega

/-- The negation of a polynomial of weighted degree at most `n` has weighted degree at most `n`. -/
theorem neg (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (-g) := by
  intro j hj
  rw [coeff_neg, natDegree_neg]
  exact hg j (by simpa using hj)

/-- A difference of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sub (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hh.neg

/-- If `deg a + w j ≤ n`, then `C a * Y ^ j` has weighted degree at most `n`. -/
theorem C_mul_X_pow {a : R[X]} {j : ℕ} (ha : a.natDegree + w * j ≤ n) :
    WeightedDegreeLE w n (C a * X ^ j) := by
  intro j' hj'
  rw [coeff_C_mul_X_pow] at hj' ⊢
  split_ifs at hj' ⊢ with h
  · subst h; exact ha
  · exact absurd rfl hj'

/-- If `deg a ≤ n`, then the constant `C a` has weighted degree at most `n`. -/
theorem C {a : R[X]} (ha : a.natDegree ≤ n) : WeightedDegreeLE w n (C a : R[X][Y]) := by
  simpa using C_mul_X_pow (w := w) (j := 0) (a := a) (by simpa using ha)

/-- A scalar multiple of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem smul (hg : WeightedDegreeLE w n g) (c : R) : WeightedDegreeLE w n (c • g) := by
  intro j hj
  rw [coeff_smul] at hj ⊢
  exact (Nat.add_le_add_right (natDegree_smul_le c _) _).trans (hg j fun h => by simp [h] at hj)

/-- A finite sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, WeightedDegreeLE w n (f i)) : WeightedDegreeLE w n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- If `g` and `h` have weighted degrees at most `n` and `n'`, then `g * h` has weighted degree at
most `n + n'`. -/
theorem mul (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n' h) :
    WeightedDegreeLE w (n + n') (g * h) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j, g.coeff x.1 * h.coeff x.2 ≠ 0 →
      (g.coeff x.1 * h.coeff x.2).natDegree + w * j ≤ n + n' := by
    intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := hg x.1 (left_ne_zero_of_mul hne)
    have h2 := hh x.2 (right_ne_zero_of_mul hne)
    have : w * j = w * x.1 + w * x.2 := by rw [← mul_add, hx']
    have := natDegree_mul_le (p := g.coeff x.1) (q := h.coeff x.2)
    omega
  obtain ⟨x₀, hx₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have := key x₀ hx₀ hne₀
  refine (Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ (n := n + n' - w * j)
    fun x hx => ?_) _).trans (by omega)
  by_cases hne : g.coeff x.1 * h.coeff x.2 = 0
  · simp [hne]
  have := key x hx hne
  omega

/-- The polynomial `1` has weighted degree at most `n`. -/
theorem one : WeightedDegreeLE w n (1 : R[X][Y]) := by
  simpa using C (w := w) (n := n) (a := (1 : R[X])) (by simp)

/-- If `g` has weighted degree at most `n`, then `g ^ k` has weighted degree at most `k * n`. -/
theorem pow (hg : WeightedDegreeLE w n g) (k : ℕ) : WeightedDegreeLE w (k * n) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

/-- Every `Y`-coefficient of a polynomial of weighted degree at most `n` has degree at most `n`. -/
theorem coeff_natDegree_le (hg : WeightedDegreeLE w n g) (j : ℕ) : (g.coeff j).natDegree ≤ n := by
  by_cases hj : g.coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (hg j hj)

/-- Reduction modulo a monic `Ψ` of weighted degree `w · deg_Y Ψ` preserves weighted degree. -/
theorem modByMonic {Ψ : R[X][Y]} (hΨ : Ψ.Monic) (hΨw : WeightedDegreeLE w (w * Ψ.natDegree) Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (g %ₘ Ψ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  by_cases hΨ0 : Ψ.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hΨ hΨ0, modByMonic_one]; exact zero
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
  by_cases hlt : g.natDegree < Ψ.natDegree
  · rwa [(modByMonic_eq_self_iff hΨ).mpr ((degree_le_natDegree).trans_lt
      (by rwa [degree_eq_natDegree hΨ.ne_zero, Nat.cast_lt]))]
  push Not at hlt
  have hg0 : g ≠ 0 := by rintro rfl; simp at hlt; omega
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hlcdeg : g.leadingCoeff.natDegree + w * g.natDegree ≤ n := hg _ hlc
  set a := g.natDegree - Ψ.natDegree
  have ha : a + Ψ.natDegree = g.natDegree := Nat.sub_add_cancel hlt
  set t := Polynomial.C g.leadingCoeff * X ^ a * Ψ
  have hlct : (Polynomial.C g.leadingCoeff * X ^ a).leadingCoeff * Ψ.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have htdeg : t.natDegree = g.natDegree := by
    simp only [t]; rw [natDegree_mul' hlct, natDegree_C_mul_X_pow _ _ hlc, ha]
  have htlc : t.leadingCoeff = g.leadingCoeff := by
    simp only [t]; rw [leadingCoeff_mul' hlct, leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have ht : WeightedDegreeLE w n t := by
    have h1 : WeightedDegreeLE w (g.leadingCoeff.natDegree + w * a)
        (Polynomial.C g.leadingCoeff * X ^ a) := C_mul_X_pow le_rfl
    refine (h1.mul hΨw).mono ?_
    have : w * a + w * Ψ.natDegree = w * g.natDegree := by rw [← mul_add, ha]
    omega
  have hdvd : Ψ ∣ g - (g - t) := ⟨Polynomial.C g.leadingCoeff * X ^ a, by simp only [t]; ring⟩
  rw [modByMonic_eq_of_dvd_sub hΨ hdvd]
  by_cases hz : g - t = 0
  · rw [hz, zero_modByMonic]; exact zero
  have ht0 : t ≠ 0 := fun h => hlc (by rw [← htlc, h, leadingCoeff_zero])
  have hdeg : (g - t).natDegree < g.natDegree := by
    refine (natDegree_lt_iff_degree_lt hz).mpr ?_
    refine (degree_eq_natDegree hg0).symm ▸ degree_sub_lt ?_ hg0 htlc.symm
    rw [degree_eq_natDegree hg0, degree_eq_natDegree ht0, htdeg]
  exact ih _ (hd ▸ hdeg) (hg.sub ht) rfl

end WeightedDegreeLE

/-- The monomial `Xⁱ Yʲ` of `R[X][Y]`. -/
noncomputable def monomialXY (ij : ℕ × ℕ) : R[X][Y] := Polynomial.C (X ^ ij.1) * X ^ ij.2

/-- The coefficient of `Xⁱ Yʲ` in the monomial `monomialXY ij` is `1` if `ij = (i, j)` and `0`
otherwise. -/
theorem coeff_coeff_monomialXY (ij : ℕ × ℕ) (i j : ℕ) :
    ((monomialXY ij : R[X][Y]).coeff j).coeff i = if ij = (i, j) then 1 else 0 := by
  obtain ⟨i', j'⟩ := ij
  simp only [monomialXY, coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj; simp [coeff_X_pow, eq_comm]
  · simp [hj, Ne.symm hj]

/-- If `i + w j ≤ n`, then the monomial `Xⁱ Yʲ` has weighted degree at most `n`. -/
theorem WeightedDegreeLE.monomialXY {w n : ℕ} {ij : ℕ × ℕ} (h : ij.1 + w * ij.2 ≤ n) :
    WeightedDegreeLE w n (monomialXY ij : R[X][Y]) :=
  WeightedDegreeLE.C_mul_X_pow ((Nat.add_le_add_right (natDegree_X_pow_le _) _).trans h)

/-- A polynomial of `Y`-degree `< m` whose coefficients all have degree `≤ N` lies in the span of
the monomials `Xⁱ Yʲ` with `i ≤ N` and `j < m`. -/
theorem mem_span_monomialXY_of_natDegree_lt {K : Type*} [Field K] [DecidableEq K[X][Y]]
    {g : K[X][Y]} {m N : ℕ} (hm : g.natDegree < m) (hN : ∀ j, (g.coeff j).natDegree ≤ N) :
    g ∈ Submodule.span K
      (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) :
        Finset K[X][Y]) : Set K[X][Y]) := by
  rw [as_sum_range' g m hm]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, as_sum_range' (g.coeff j) (N + 1) (Nat.lt_succ_of_le (hN j)),
    map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc,
    show (Polynomial.C (Polynomial.C ((g.coeff j).coeff i)) : K[X][Y]) =
      algebraMap K K[X][Y] ((g.coeff j).coeff i) from rfl, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

end Polynomial.Bivariate

end CurveSource01

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurveIntersection.lean
section CurveSource02
/-!
# Common zeros of two plane curves

Let `K` be a field and let `f, g ∈ K[X, Y]` with `f` irreducible and `f ∤ g`. Then `f` and `g`
have only finitely many common zeros in `K²`, and their number is bounded in terms of the degrees
of `f` and `g` alone. We prove the crude bound `2 D³` when every coefficient of `f` and `g`, viewed
as polynomials in `Y` over `K[X]`, has degree at most `D` and both have `Y`-degree at most `D`.
This is a weak form of Bézout's theorem: the `X`-coordinate of a common zero is a root of the
resultant `Res_Y(f, g)`, which is nonzero by Gauss's lemma, and above each such root the fibre of
`f` (or of `g`) is a nonzero polynomial of degree at most `D`.

## Main results

* `Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd`: the bound for bivariate
  polynomials `K[X][Y]` and a finite set of common zeros.
* `MvPolynomial.ncard_zeroSet_inter_le_of_not_dvd`: the bound `2 d³` for `f, g ∈ K[X₀, X₁]` of
  total degree at most `d`.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial

/-- The determinant of a square matrix of polynomials whose entries have degree at most `D`
has degree at most `D` times the size of the matrix. -/
theorem natDegree_det_le_card_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R[X]) {D : ℕ} (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (M (σ i) i).natDegree) D
    fun i _ => h _ _
  rwa [Finset.card_univ, smul_eq_mul] at this

/-- The resultant of two polynomials over `R[X]` whose coefficients have degree at most `D` has
degree at most `(m + n) D`. -/
theorem natDegree_resultant_le_add_mul {R : Type*} [CommRing R] (f g : R[X][Y]) (m n : ℕ)
    {D : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (resultant f g m n).natDegree ≤ (m + n) * D := by
  refine (natDegree_det_le_card_mul (D := D) _ fun i j => ?_).trans (by simp)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]

end Polynomial

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- The fibre of a bivariate polynomial `h` over `x = a` vanishes identically if and only if
`X - a` divides `h`. -/
theorem map_evalRingHom_eq_zero_iff {h : K[X][Y]} {a : K} :
    h.map (evalRingHom a) = 0 ↔ C (X - C a) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [dvd_iff_isRoot]

/-- If `f` is irreducible and `f ∤ g`, the fibres of `f` and `g` over a point never both vanish
identically. -/
theorem map_evalRingHom_ne_zero_or {f g : K[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g) (a : K) :
    f.map (evalRingHom a) ≠ 0 ∨ g.map (evalRingHom a) ≠ 0 := by
  by_contra! h
  rw [map_evalRingHom_eq_zero_iff, map_evalRingHom_eq_zero_iff] at h
  have hu : ¬ IsUnit (C (X - C a) : K[X][Y]) := mt isUnit_C.mp (not_isUnit_X_sub_C a)
  obtain ⟨u, hu'⟩ := (hf.dvd_iff.mp h.1).resolve_left hu
  exact hfg (Units.mul_right_dvd.mp (hu' ▸ h.2))

/-- A polynomial of degree at most `D` has at most `D` distinct roots. -/
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)

/-- A finite set of points, each lying over a point of `A` and on the zero set of a nonzero
polynomial of degree at most `D` attached to that point, has at most `#A * D` elements. -/
theorem card_le_card_mul_of_fibres [DecidableEq K] (A : Finset K) (T : Finset (K × K))
    (h : K → K[X]) {D : ℕ} (hA : ∀ P ∈ T, P.1 ∈ A ∧ h P.1 ≠ 0 ∧ (h P.1).IsRoot P.2)
    (hD : ∀ a ∈ A, (h a).natDegree ≤ D) : T.card ≤ A.card * D := by
  classical
  have hT : T ⊆ A.biUnion fun a => {a} ×ˢ (h a).roots.toFinset := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hA P hP
    exact Finset.mem_biUnion.mpr ⟨P.1, h1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Multiset.mem_toFinset.mpr ((mem_roots h2).mpr h3)⟩⟩
  refine (Finset.card_le_card hT).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul A _ D fun a ha => ?_
  rw [Finset.card_product, Finset.card_singleton, one_mul]
  exact card_roots_toFinset_le _ (hD a ha)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If `f` is irreducible of positive `Y`-degree and `f ∤ g`, the resultant `Res_Y(f, g)` is
nonzero. -/
theorem resultant_ne_zero_of_irreducible_of_not_dvd {f g : K[X][Y]} (hf : Irreducible f)
    (hpos : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let L := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] L) := IsFractionRing.injective _ _
  have hprim : f.IsPrimitive := hf.isPrimitive hpos
  have hfL : Irreducible (f.map (algebraMap K[X] L)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hcop : IsCoprime (f.map (algebraMap K[X] L)) (g.map (algebraMap K[X] L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).mpr
      (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr)
  have hres := mt resultant_eq_zero_iff.mp (fun h => h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

/-- **A weak Bézout bound.** Let `f, g ∈ K[X][Y]` with `f` irreducible and `f ∤ g`, and suppose
that `f` and `g` have `Y`-degree at most `D` and coefficients of degree at most `D`. Then any
finite set of common zeros of `f` and `g` in `K²` has at most `2 D³` elements. -/
theorem card_le_of_evalEval_eq_zero_of_not_dvd [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hfg : ¬ f ∣ g) {D : ℕ} (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D) (hfn : f.natDegree ≤ D) (hgn : g.natDegree ≤ D)
    (T : Finset (K × K)) (hT : ∀ P ∈ T, f.evalEval P.1 P.2 = 0 ∧ g.evalEval P.1 P.2 = 0) :
    T.card ≤ 2 * D ^ 3 := by
  by_cases h0 : f.natDegree = 0
  · obtain ⟨p, rfl⟩ : ∃ p, f = C p := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    have hp0 : p ≠ 0 := C_ne_zero.mp hf.ne_zero
    refine (card_le_card_mul_of_fibres p.roots.toFinset T (fun a => g.map (evalRingHom a))
      (D := D) (fun P hP => ?_) (fun a _ => natDegree_map_le.trans hgn)).trans ?_
    · have h1 : p.eval P.1 = 0 := by simpa [evalEval_C] using (hT P hP).1
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr h1),
        (map_evalRingHom_ne_zero_or hf hfg P.1).resolve_left (not_not.mpr (by simp [h1])), ?_⟩
      simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).2
    · have hp : p.natDegree ≤ D := by simpa using hfD 0
      calc p.roots.toFinset.card * D ≤ D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hp)
        _ ≤ 2 * D ^ 3 := by
            rcases Nat.eq_zero_or_pos D with rfl | hD
            · simp
            · nlinarith [Nat.one_le_pow 1 D hD]
  · have hr := resultant_ne_zero_of_irreducible_of_not_dvd hf h0 hfg
    obtain ⟨u, v, -, -, huv⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine (card_le_card_mul_of_fibres (resultant f g).roots.toFinset T
      (fun a => f.map (evalRingHom a)) (D := D) (fun P hP => ?_)
      (fun a _ => natDegree_map_le.trans hfn)).trans ?_
    · have h1 : (resultant f g).eval P.1 = 0 := by
        simpa [evalEval_add, evalEval_mul, evalEval_C, (hT P hP).1, (hT P hP).2] using
          (congrArg (evalEval P.1 P.2) huv).symm
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hr).mpr h1), fun hz => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := (map_evalRingHom_eq_zero_iff).mp hz
        have hw0 : w ≠ 0 := by rintro rfl; exact hf.ne_zero (by simpa using hw)
        apply h0
        rw [hw, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero _)) hw0, natDegree_C, zero_add]
        exact natDegree_eq_zero_of_isUnit
          ((hf.isUnit_or_isUnit hw).resolve_left (mt isUnit_C.mp (not_isUnit_X_sub_C _)))
      · simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).1
    · have hdeg : (resultant f g).natDegree ≤ (D + D) * D :=
        (natDegree_resultant_le_add_mul f g _ _ hfD hgD).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add hfn hgn))
      calc (resultant f g).roots.toFinset.card * D ≤ (D + D) * D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hdeg)
        _ = 2 * D ^ 3 := by ring

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- Evaluating `equivMvPolynomial R f` at `p` is evaluating `f` at `(p 0, p 1)`. -/
theorem eval_equivMvPolynomial (f : R[X][Y]) (p : Fin 2 → R) :
    MvPolynomial.eval p (equivMvPolynomial R f) = f.evalEval (p 0) (p 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, evalEval_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C]

/-- The coefficient of `X₀ⁱ X₁ʲ` in `equivMvPolynomial R f` is the coefficient of `Xⁱ` in the
coefficient of `Yʲ` in `f`. -/
theorem coeff_equivMvPolynomial (f : R[X][Y]) (i j : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (equivMvPolynomial R f) =
      (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      have hmon : equivMvPolynomial R (monomial n (monomial m c)) =
          MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) c := by
        simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial, coeff_monomial]
      by_cases hn : n = j
      · subst hn
        rw [if_pos rfl, coeff_monomial]
        by_cases hm : m = i
        · simp [hm]
        · rw [if_neg, if_neg hm]
          intro h
          exact hm (by simpa using congrArg (· 0) h)
      · rw [if_neg hn, coeff_zero, if_neg]
        intro h
        exact hn (by simpa using congrArg (· 1) h)

/-- The coefficients of `f`, and its `Y`-degree, are bounded by the total degree of the
corresponding polynomial in two variables. -/
theorem natDegree_coeff_add_le_totalDegree (f : R[X][Y]) (j : ℕ) (hj : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (equivMvPolynomial R f).totalDegree := by
  have h := coeff_equivMvPolynomial f (f.coeff j).natDegree j
  rw [coeff_natDegree] at h
  have hne : MvPolynomial.coeff (Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j)
      (equivMvPolynomial R f) ≠ 0 := by
    rw [h]
    exact leadingCoeff_ne_zero.mpr hj
  simpa [Finsupp.sum_add_index, Finsupp.sum_single_index] using
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)

/-- The `Y`-degree of `f` is at most the total degree of the corresponding polynomial in two
variables. -/
theorem natDegree_le_totalDegree (f : R[X][Y]) :
    f.natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (Nat.le_add_left _ _).trans
      (natDegree_coeff_add_le_totalDegree f _ (leadingCoeff_ne_zero.mpr hf))

end Polynomial.Bivariate

end CurveSource02

-- Source: StacksFrontier/RingTheory/Polynomial/MonicNormalization.lean
section CurveSource03
/-!
# Normalizing an absolutely irreducible plane curve to be monic and separable in `Y`

Let `F` be a finite field and let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`,
of total degree `d`. If `F` has more than `d + 1` elements there is a shear
`(x, y) ↦ (x + a y, y)` of the plane after which `f`, rescaled by a constant, becomes a polynomial
`g ∈ F[X][Y]` which is monic of degree `d` in `Y`, has weighted degree at most `d` for the weights
`1, 1`, has nonzero `Y`-derivative, is still irreducible over the algebraic closure, and has as
many zeros in `F²` as `f`.

The leading coefficient of the sheared polynomial in `Y` is `f_d(a, 1)`, where `f_d` is the top
homogeneous component of `f`; it vanishes for at most `d` values of `a`. Its `Y`-derivative is the
shear of `a ∂f/∂x + ∂f/∂y`, which vanishes for at most one value of `a`: the two partial
derivatives cannot both vanish, since otherwise `f` would be a `p`-th power.

## Main definitions

* `MvPolynomial.shear`: the automorphism `(x, y) ↦ (x + a y, y)` of `R[x, y]`.

## Main results

* `MvPolynomial.exists_pow_eq_of_forall_pderiv_eq_zero`: over a perfect ring of characteristic
  `p`, a polynomial all of whose partial derivatives vanish is a `p`-th power.
* `MvPolynomial.irreducible_of_irreducible_map`: a polynomial over a field which is irreducible
  over an extension field is irreducible.
* `MvPolynomial.exists_monic_normalization`: the normalization.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace MvPolynomial

section PthPower

variable {σ R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]

/-- In characteristic `p`, if every partial derivative of `f` vanishes then every exponent of
every monomial of `f` is divisible by `p`. -/
theorem dvd_of_forall_pderiv_eq_zero {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
  classical
  by_contra hp
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr fun h0 => hp (h0 ▸ dvd_zero p)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
    eq_comm, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact (mem_support_iff.mp hm) hc
  · rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hmi,
      CharP.cast_eq_zero_iff R p] at hc
    exact hp hc

/-- Over a perfect ring of characteristic `p`, a polynomial all of whose partial derivatives
vanish is a `p`-th power. -/
theorem exists_pow_eq_of_forall_pderiv_eq_zero [Fact p.Prime] [PerfectRing R p]
    {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0) : ∃ g : MvPolynomial σ R, g ^ p = f := by
  classical
  set g' : MvPolynomial σ R := ∑ m ∈ f.support,
    monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m) (coeff m f)
  have hg' : expand p g' = f := by
    conv_rhs => rw [← support_sum_monomial_coeff f]
    simp only [g', map_sum, expand_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m := by
      ext i
      simp [Nat.mul_div_cancel' (dvd_of_forall_pderiv_eq_zero p h hm i)]
    rw [hm']
  refine ⟨map ((frobeniusEquiv R p).symm : R →+* R) g', ?_⟩
  have : (frobenius R p).comp ((frobeniusEquiv R p).symm : R →+* R) = RingHom.id R := by
    ext x; exact frobenius_apply_frobeniusEquiv_symm R p x
  rw [← map_frobenius_expand p, ← map_expand, map_map, this, map_id, hg']

end PthPower

section Shear

variable {R : Type*} [CommRing R]

/-- The shear `(x, y) ↦ (x + a y, y)` of the plane, as an automorphism of `R[x, y]`. -/
noncomputable def shear (a : R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + C a * X 1, X 1]) (aeval ![X 0 - C a * X 1, X 1])
    (by ext i : 1; fin_cases i <;> simp) (by ext i : 1; fin_cases i <;> simp)

/-- The shear substitutes `x + a y` for `x` and `y` for `y`. -/
theorem shear_apply (a : R) (f : MvPolynomial (Fin 2) R) :
    shear a f = aeval ![X 0 + C a * X 1, X 1] f := rfl

/-- Evaluating a sheared polynomial at `(x₀, x₁)` is evaluating the original polynomial at
`(x₀ + a x₁, x₁)`. -/
theorem eval_shear (a : R) (f : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    eval x (shear a f) = eval ![x 0 + a * x 1, x 1] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, hp]; fin_cases n <;> simp [shear_apply]

/-- The shear commutes with mapping the coefficients along a ring homomorphism `φ`. -/
theorem map_shear {S : Type*} [CommRing S] (φ : R →+* S) (a : R) (f : MvPolynomial (Fin 2) R) :
    map φ (shear a f) = shear (φ a) (map φ f) := by
  rw [shear_apply, shear_apply, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  refine congrArg (fun s => bind₁ s (map φ f)) (_root_.funext fun i => ?_)
  fin_cases i <;> simp

/-- The chain rule for the shear: `∂/∂y (f (x + a y, y)) = (a ∂f/∂x + ∂f/∂y) (x + a y, y)`. -/
theorem pderiv_one_shear (a : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 1 (shear a f) = shear a (C a * pderiv 0 f + pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    fin_cases n <;> simp [shear_apply] <;> ring

/-- The shear is a linear change of variables, so it preserves homogeneity of every degree. -/
theorem isHomogeneous_shear (a : R) {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shear a f).IsHomogeneous n := by
  have h := hf.aeval (![X 0 + C a * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).add ((isHomogeneous_C _ a).mul (isHomogeneous_X R 1))
    · simpa using isHomogeneous_X R 1
  rw [shear_apply]
  simpa [one_mul] using h

/-- The shear does not increase the total degree: it sends each homogeneous component of `f` to a
homogeneous polynomial of the same degree. -/
theorem totalDegree_shear_le (a : R) (f : MvPolynomial (Fin 2) R) :
    (shear a f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- The dehomogenization `G(t, 1)` of `G`, evaluated at `a`, is `G(a, 1)`. -/
theorem eval_aeval_X_one (a : R) (G : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, 1] G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply,
    show (fun i => Polynomial.aeval a (![Polynomial.X, 1] i)) = ![a, 1] from by
      funext i; fin_cases i <;> simp]
  rfl

/-- The coefficient of `y ^ d` in a homogeneous polynomial of degree `d` in `x, y` is its value
at `(0, 1)`. -/
theorem IsHomogeneous.coeff_single_one_eq_eval {G : MvPolynomial (Fin 2) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : coeff (Finsupp.single 1 d) G = eval ![0, 1] G := by
  conv_lhs => rw [← Polynomial.homogenize_eq_of_isHomogeneous hG rfl]
  rw [Polynomial.coeff_homogenize]
  simp only [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Finsupp.single_eq_same,
    zero_add, if_true, Polynomial.coeff_zero_eq_eval_zero, eval_aeval_X_one]

/-- The coefficient of `y ^ d` after the shear is the top homogeneous component evaluated at
`(a, 1)`. -/
theorem coeff_single_one_shear (a : R) (f : MvPolynomial (Fin 2) R) (d : ℕ) :
    coeff (Finsupp.single 1 d) (shear a f) = eval ![a, 1] (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, coeff_sum, Finset.sum_eq_single d]
  · rw [(isHomogeneous_shear a (homogeneousComponent_isHomogeneous d f)).coeff_single_one_eq_eval,
      eval_shear]
    simp
  · intro i _ hid
    refine (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).coeff_eq_zero ?_
    simpa using Ne.symm hid
  · intro hd'
    rw [homogeneousComponent_eq_zero d f (by simpa [Nat.lt_succ_iff] using hd'), map_zero,
      coeff_zero]

end Shear

end MvPolynomial

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `equivMvPolynomial` commutes with change of coefficients. -/
theorem equivMvPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (q : R[X][Y]) :
    equivMvPolynomial S (q.map (mapRingHom φ)) =
      MvPolynomial.map φ (equivMvPolynomial R q) := by
  ext m
  obtain ⟨i, j, rfl⟩ : ∃ i j, m = Finsupp.single 0 i + Finsupp.single 1 j :=
    ⟨m 0, m 1, by ext k; fin_cases k <;> simp⟩
  rw [coeff_equivMvPolynomial, MvPolynomial.coeff_map, coeff_equivMvPolynomial]
  simp [Polynomial.coeff_map]

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

/-- **Normalization of an absolutely irreducible plane curve.** Let `F` be a finite field and
let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`, with `deg f + 1 < #F`. Then
after a shear `(x, y) ↦ (x + a y, y)` and a rescaling, `f` becomes `g ∈ F[X][Y]`, monic in `Y`
of degree `deg f > 0`, of weighted degree at most `deg f` for the weights `1, 1`, with nonzero
`Y`-derivative, still irreducible over the algebraic closure, and with as many zeros in `F²`. -/
theorem exists_monic_normalization {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F)
    (hf : Irreducible (f.map (algebraMap F (AlgebraicClosure F))))
    (hq : f.totalDegree + 1 < Fintype.card F) :
    ∃ g : F[X][X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree = f.totalDegree ∧
      Polynomial.Bivariate.WeightedDegreeLE 1 g.natDegree g ∧ derivative g ≠ 0 ∧
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
      {p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard =
        {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
  classical
  set φ := algebraMap F (AlgebraicClosure F)
  -- The two partial derivatives of `f` do not both vanish: otherwise `f` is a `p`-th power.
  have hpd : pderiv 0 f ≠ 0 ∨ pderiv 1 f ≠ 0 := by
    by_contra! h
    obtain ⟨p, _⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p (f := f)
      (fun i => by fin_cases i; exacts [h.1, h.2])
    rw [← hg, map_pow] at hf
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one hf
  -- Hence `a ∂f/∂x + ∂f/∂y ≠ 0` for all but at most one `a`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : F, ∀ a, a ≠ a₀ → C a * pderiv 0 f + pderiv 1 f ≠ 0 := by
    by_cases hex : ∃ a₀ : F, C a₀ * pderiv 0 f + pderiv 1 f = 0
    · obtain ⟨a₀, h₀⟩ := hex
      refine ⟨a₀, fun a ha h => ?_⟩
      have h₁ : C (a - a₀) * pderiv 0 f = 0 := by
        rw [C_sub]; linear_combination h - h₀
      rcases mul_eq_zero.mp h₁ with h₂ | h₂
      · exact ha (sub_eq_zero.mp (C_eq_zero.mp h₂))
      · rw [h₂, mul_zero, zero_add] at h₀
        exact hpd.elim (· h₂) (· h₀)
    · exact ⟨0, fun a _ h => hex ⟨a, h⟩⟩
  set d := f.totalDegree with hd
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by rw [h, map_zero])
  -- `f` is not constant.
  have hd0 : d ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, map_C] at hf
    by_cases hb : φ (coeff 0 f) = 0
    · exact hf.ne_zero (by rw [hb, map_zero])
    · exact hf.not_isUnit ((isUnit_iff_ne_zero.mpr hb).map C)
  -- The top homogeneous component `H` of `f`, and its dehomogenization `P(t) = H(t, 1)`.
  set H := homogeneousComponent d f
  have hH : H.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hH0 : H ≠ 0 := by
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0)
      fun s => s.sum fun _ e => e
    intro h
    have := congrArg (coeff m) h
    rw [coeff_homogeneousComponent, if_pos (show m.degree = d from hmd.symm),
      coeff_zero] at this
    exact mem_support_iff.mp hm this
  set P : Polynomial F := aeval ![Polynomial.X, 1] H
  have hP0 : P ≠ 0 := fun h => hH0 <| by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hH h, Polynomial.homogenize_zero]
  have hPd : P.natDegree ≤ d :=
    (aeval_natDegree_le (n := 1) H hH.totalDegree_le _ fun i => by fin_cases i <;> simp).trans
      (by rw [mul_one])
  -- Choose `a` with `P(a) ≠ 0` and `a ≠ a₀`.
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert a₀ P.roots.toFinset) (t := Finset.univ) <| by
      rw [Finset.card_univ]
      refine lt_of_le_of_lt ((Finset.card_insert_le _ _).trans ?_) hq
      exact Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hPd)) 1
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
    Polynomial.IsRoot.def, eval_aeval_X_one] at ha
  obtain ⟨haa₀, hc⟩ := ha
  set c := eval ![a, 1] H
  -- The sheared polynomial, as a polynomial in `Y` over `F[X]`.
  set f' := shear a f
  set E := equivMvPolynomial F
  set g' : F[X][X] := E.symm f'
  have hEg' : E g' = f' := E.apply_symm_apply f'
  have htd : (E g').totalDegree ≤ d := hEg' ▸ totalDegree_shear_le a f
  have hcoeff : ∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ d := fun j hj =>
    (natDegree_coeff_add_le_totalDegree g' j hj).trans htd
  have hlead : g'.coeff d = Polynomial.C c := by
    ext i
    rw [← coeff_equivMvPolynomial g' i d, Polynomial.coeff_C]
    split_ifs with hi
    · rw [hi, Finsupp.single_zero, zero_add, hEg', coeff_single_one_shear]
    · by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans htd
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl] at this
      omega
  have hnat' : g'.natDegree = d := by
    exact le_antisymm ((natDegree_le_totalDegree g').trans htd)
      (le_natDegree_of_ne_zero (by rw [hlead]; exact Polynomial.C_ne_zero.mpr hc))
  have hder' : derivative g' ≠ 0 := by
    intro h
    have := pderiv_one_equivMvPolynomial g'
    rw [h, map_zero, hEg', pderiv_one_shear] at this
    exact ha₀ a haa₀ ((shear a).injective (this.trans (map_zero _).symm))
  -- Rescale to make it monic.
  have hu : (Polynomial.C c⁻¹ : F[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero hc)
  set g : F[X][X] := Polynomial.C (Polynomial.C c⁻¹) * g'
  have hnat : g.natDegree = d := by rw [Polynomial.natDegree_C_mul hu, hnat']
  have hEg : E g = C c⁻¹ * f' := by
    rw [map_mul, hEg', equivMvPolynomial_C_C]
  have hev : ∀ x y : F, g.evalEval x y = c⁻¹ * eval ![x + a * y, y] f := by
    intro x y
    have := eval_equivMvPolynomial g ![x, y]
    rw [hEg, map_mul, eval_C, eval_shear] at this
    simpa using this.symm
  refine ⟨g, ?_, by omega, hnat, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul, hlead,
      ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  · intro j hj
    rw [Polynomial.coeff_C_mul] at hj ⊢
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), hnat, one_mul]
    exact hcoeff j (right_ne_zero_of_mul hj)
  · rw [Polynomial.derivative_C_mul]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hder'
  · have hmap : equivMvPolynomial (AlgebraicClosure F) (g.map (mapRingHom φ)) =
        C (φ c⁻¹) * shear (φ a) (map φ f) := by
      rw [equivMvPolynomial_map, hEg, map_mul, map_C, map_shear]
    rw [← (equivMvPolynomial (AlgebraicClosure F)).symm_apply_apply (g.map (mapRingHom φ)), hmap,
      MulEquiv.irreducible_iff, irreducible_isUnit_mul
        ((isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr (inv_ne_zero hc))).map C),
      MulEquiv.irreducible_iff]
    exact hf
  · have hinj : Function.Injective fun P : F × F => ![P.1 + a * P.2, P.2] := by
      intro P Q h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext (by simpa [h1] using h0) h1
    have hset : {p : Fin 2 → F | eval p f = 0} =
        (fun P : F × F => ![P.1 + a * P.2, P.2]) '' {P : F × F | g.evalEval P.1 P.2 = 0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_image, hev, mul_eq_zero, inv_eq_zero, hc, false_or]
      have hp : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
      constructor
      · intro h
        exact ⟨(p 0 - a * p 1, p 1), by simpa [hp] using h, by simpa using hp⟩
      · rintro ⟨P, hP, rfl⟩
        exact hP
    rw [hset, Set.ncard_image_of_injective _ hinj]

end MvPolynomial

end CurveSource03

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolvent.lean
section CurveSource04
/-!
# The Galois resolvent of a polynomial

For labelled roots `b` of `f`, the separating linear form gives `t(π) = ∑ i, c i * b (π i)`.
The resolvent `∏ π, (X - C (t π))` and its discriminant are symmetric in `b`. Express their
coefficients in the elementary symmetric polynomials to specialize them and bound their degrees.
-/

open Polynomial Finset Nat

noncomputable section

namespace Polynomial

namespace GaloisResolvent

variable (m : ℕ)

/-- The ring `ℤ[γ₁, …, γₘ]` of the universal coefficients of the linear form. -/
abbrev CoeffRing := MvPolynomial (Fin m) ℤ

/-- The ring `ℤ[γ][u₁, …, uₘ]` of the universal roots. -/
abbrev RootRing := MvPolynomial (Fin m) (CoeffRing m)

/-- The universal value of the linear form `∑ γᵢ u_{π i}`. -/
def t (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∑ i, MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X (π i)

/-- Permuting the universal roots by `e` sends `t(π)` to `t(e π)`. -/
theorem rename_t (e π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename e (t m π) = t m (e * π) := by
  simp [t, map_sum, Equiv.Perm.mul_apply]

/-- The universal resolvent `∏_π (T - t(π))`. -/
def Φ : (RootRing m)[X] := ∏ π : Equiv.Perm (Fin m), (X - C (t m π))

/-- The universal discriminant `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def Δ : RootRing m := ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ univ.erase π, (t m π - t m π')

/-- Reindexing by left multiplication by `e`: the product of `F` over the permutations other than
`e π` equals the product of `F (e ρ)` over the permutations `ρ` other than `π`. -/
theorem prod_erase_mul_left {M : Type*} [CommMonoid M] (e π : Equiv.Perm (Fin m))
    (F : Equiv.Perm (Fin m) → M) :
    ∏ ρ ∈ univ.erase (e * π), F ρ = ∏ ρ ∈ univ.erase π, F (e * ρ) := by
  refine Finset.prod_nbij' (e⁻¹ * ·) (e * ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (by rw [← h]; group)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (mul_left_cancel h)
  · simp
  · simp
  · simp

/-- The universal resolvent `Φ m` is invariant under permutations of the universal roots. -/
theorem map_rename_Φ (e : Equiv.Perm (Fin m)) :
    (Φ m).map (MvPolynomial.rename e).toRingHom = Φ m := by
  simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ (fun _ => rfl)

/-- The universal discriminant `Δ m` is invariant under permutations of the universal roots. -/
theorem rename_Δ (e : Equiv.Perm (Fin m)) : MvPolynomial.rename e (Δ m) = Δ m := by
  simp only [Δ, map_prod, map_sub, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ fun π => (prod_erase_mul_left m e π
    (fun π' => t m (e * π) - t m π')).symm

/-- Every coefficient of the universal resolvent `Φ m` is symmetric in the universal roots. -/
theorem isSymmetric_coeff_Φ (k : ℕ) : (Φ m |>.coeff k).IsSymmetric := fun e => by
  have := congrArg (fun P => P.coeff k) (map_rename_Φ m e)
  simpa using this

/-- The universal discriminant `Δ m` is symmetric in the universal roots. -/
theorem isSymmetric_Δ : (Δ m).IsSymmetric := rename_Δ m

/-- Write a symmetric polynomial in the universal roots as a polynomial in the elementary
symmetric polynomials (the fundamental theorem of symmetric polynomials). -/
def desym (s : RootRing m) (hs : s.IsSymmetric) : MvPolynomial (Fin m) (CoeffRing m) :=
  (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩

/-- Substituting the elementary symmetric polynomials into `desym m s hs` recovers `s`. -/
theorem aeval_desym (s : RootRing m) (hs : s.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) (CoeffRing m) (i + 1))
      (desym m s hs) = s := by
  rw [← MvPolynomial.esymmAlgHom_apply]
  show ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m))
    ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩)).val = s
  rw [AlgEquiv.apply_symm_apply]

variable {m} {A B : Type*} [CommRing A] [CommRing B]

/-- Specialize the elementary symmetric polynomials to the signed coefficients of `f` and keep the
coefficients of the linear form as variables. -/
def κ (f : A[X]) : MvPolynomial (Fin m) (CoeffRing m) →+* MvPolynomial (Fin m) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (Int.castRingHom A))
    (fun j : Fin m => MvPolynomial.C ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))))

/-- Evaluation of the universal roots at `b` and of the universal coefficients at `ψ ∘ c`. -/
def evalRoot (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) : RootRing m →+* B :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (Int.castRingHom B) fun i => ψ (c i)) b

/-- `evalRoot ψ c b` sends `t(π)` to `∑ᵢ ψ (c i) * b (π i)`. -/
theorem evalRoot_t (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) (π : Equiv.Perm (Fin m)) :
    evalRoot ψ c b (t m π) = ∑ i, ψ (c i) * b (π i) := by
  simp [evalRoot, t]

/-- Evaluating the `n`-th elementary symmetric polynomial at `b` gives the `n`-th elementary
symmetric function of the values of `b`. -/
theorem eval₂_esymm {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
    (g : R →+* S) (b : σ → S) (n : ℕ) :
    MvPolynomial.eval₂ g b (MvPolynomial.esymm σ R n) = (univ.val.map b).esymm n := by
  simp_rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X, Finset.esymm_map_val]

/-- **The specialization of a symmetric function.** If `f` maps to `∏ (X - b i)`, then evaluating
the specialization of a symmetric polynomial `s` at `c` is evaluating `s` at the roots `b`. -/
theorem map_eval_κ_desym (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (s : RootRing m) (hs : s.IsSymmetric) :
    ψ (MvPolynomial.eval c (κ f (desym m s hs))) = evalRoot ψ c b s := by
  conv_rhs => rw [← aeval_desym m s hs]
  generalize desym m s hs = P
  have hγ : ∀ r : CoeffRing m, ψ (MvPolynomial.eval₂ (Int.castRingHom A) c r) =
      MvPolynomial.eval₂ (Int.castRingHom B) (fun i => ψ (c i)) r := by
    intro r
    rw [MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hvieta : ∀ j : Fin m, ψ ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))) =
      (univ.val.map b).esymm ((j : ℕ) + 1) := by
    intro j
    have hcoeff := congrArg (fun P => P.coeff (m - ((j : ℕ) + 1))) hb
    simp only [coeff_map] at hcoeff
    rw [Finset.prod_eq_multiset_prod] at hcoeff
    rw [show (univ.val.map fun i => X - C (b i)) = (univ.val.map b).map (fun t => X - C t) by
      rw [Multiset.map_map]; rfl] at hcoeff
    rw [Multiset.prod_X_sub_C_coeff _ (by simp)] at hcoeff
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcoeff
    have hk : m - (m - ((j : ℕ) + 1)) = (j : ℕ) + 1 := by omega
    rw [hk] at hcoeff
    rw [map_mul, hcoeff, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  induction P using MvPolynomial.induction_on with
  | C a => simpa [κ, evalRoot] using hγ a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    congr 1
    simp only [κ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_C, evalRoot,
      MvPolynomial.coe_eval₂Hom, eval₂_esymm, hvieta]

variable (m) in
/-- The universal resolvent `Φ m` is monic. -/
theorem monic_Φ : (Φ m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable (m) in
/-- The universal resolvent `Φ m` has degree `m !`. -/
theorem natDegree_Φ : (Φ m).natDegree = m ! := by
  rw [Φ, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp [Fintype.card_perm]

/-- The specialization of a universal polynomial with symmetric coefficients of degree at most
`m !`. -/
def specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) : A[X] :=
  ∑ k ∈ range (m ! + 1), C (MvPolynomial.eval c (κ f (desym m _ (hP k)))) * X ^ k

/-- If `f` maps to `∏ (X - b i)` under `ψ`, then the image under `ψ` of `specPoly f c P hP` is
`P` with its coefficients evaluated by `evalRoot ψ c b`. -/
theorem map_specPoly (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (hdeg : P.natDegree ≤ m !) :
    (specPoly f c P hP).map ψ = P.map (evalRoot ψ c b) := by
  rw [specPoly, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    map_eval_κ_desym f ψ b hb c]
  conv_rhs => rw [(P.map (evalRoot ψ c b)).as_sum_range' (m ! + 1)
    ((natDegree_map_le).trans_lt (Nat.lt_succ_of_le hdeg))]
  simp [coeff_map, C_mul_X_pow_eq_monomial]

/-- The `k`-th coefficient of `specPoly f c P hP`. -/
private theorem coeff_specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (k : ℕ) :
    (specPoly f c P hP).coeff k =
      if k ∈ range (m ! + 1) then MvPolynomial.eval c (κ f (desym m _ (hP k))) else 0 := by
  simp only [specPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

end GaloisResolvent

open GaloisResolvent

variable {m : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The **Galois resolvent** `Φ(T) = ∏_π (T - ∑ᵢ cᵢ b_{π i})` of `f` for the linear form with
coefficients `c`, where the `b i` are the roots of `f`; its coefficients are polynomials in the
coefficients of `f` and in `c`, by the fundamental theorem of symmetric polynomials. -/
def galoisResolvent (f : A[X]) (c : Fin m → A) : A[X] :=
  specPoly f c (Φ m) (isSymmetric_coeff_Φ m)

variable (m) in
/-- The discriminant of the Galois resolvent as a polynomial in the coefficients `c` of the linear
form. -/
def resolventDiscPoly (f : A[X]) : MvPolynomial (Fin m) A :=
  κ f (desym m (Δ m) (isSymmetric_Δ m))

/-- The **resolvent discriminant** `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def resolventDisc (f : A[X]) (c : Fin m → A) : A :=
  MvPolynomial.eval c (resolventDiscPoly m f)

/-- Specializing the resolvent gives the values of the separating linear form on the labelled roots. -/
theorem galoisResolvent_spec (f : A[X]) (c : Fin m → A) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) :
    (galoisResolvent f c).map ψ = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, ψ (c i) * b (π i))) ∧
      ψ (resolventDisc f c) = ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ Finset.univ.erase π,
        ((∑ i, ψ (c i) * b (π i)) - ∑ i, ψ (c i) * b (π' i)) := by
  have hΔ : ψ (resolventDisc f c) = evalRoot ψ c b (Δ m) := map_eval_κ_desym f ψ b hb c _ _
  refine ⟨?_, ?_⟩
  · rw [galoisResolvent, map_specPoly f ψ b hb c _ _ (natDegree_Φ m).le, Φ, Polynomial.map_prod]
    simp [evalRoot_t]
  · rw [hΔ, Δ]; simp [evalRoot_t]

/-- The Galois resolvent `galoisResolvent f c` is monic. -/
theorem galoisResolvent_monic (f : A[X]) (c : Fin m → A) : (galoisResolvent f c).Monic := by
  nontriviality A
  have hdeg : (galoisResolvent f c).natDegree ≤ m ! := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [galoisResolvent, coeff_specPoly, if_neg (by simpa using hk)]
  refine monic_of_natDegree_le_of_coeff_eq_one _ hdeg ?_
  rw [galoisResolvent, coeff_specPoly, if_pos (by simp)]
  have h1 : (Φ m).coeff (m !) = 1 := by
    rw [← natDegree_Φ m]; exact monic_Φ m
  have : desym m _ (isSymmetric_coeff_Φ m (m !)) = 1 := by
    rw [show desym m _ (isSymmetric_coeff_Φ m (m !)) = desym m 1 MvPolynomial.IsSymmetric.one
      by simp only [desym, h1]]
    simp only [desym]
    exact (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm.map_one
  rw [this, map_one, map_one]

namespace GaloisResolvent

/-- If the coefficients of `f ∈ R[X][X]` have degree at most `d`, then evaluating `κ f P` at
constants `C (c i)` gives a polynomial of degree at most `P.totalDegree * d`. -/
theorem natDegree_eval_κ_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R) (d : ℕ)
    (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : MvPolynomial (Fin m) (CoeffRing m)) :
    (MvPolynomial.eval (fun i => C (c i)) (κ f P)).natDegree ≤ P.totalDegree * d := by
  rw [κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  refine OMA.KacQuasifree.H1.natDegree_eval₂_le _ (fun r => ?_) _ P (fun j => ?_)
  · have : (MvPolynomial.eval fun i => C (c i)) (MvPolynomial.map (Int.castRingHom R[X]) r) =
        C (MvPolynomial.eval₂ (Int.castRingHom R) c r) := by
      rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
      congr 1
    simp only [RingHom.comp_apply]
    rw [this, natDegree_C]
  simp only [Function.comp_apply, MvPolynomial.eval_C]
  refine (natDegree_mul_le).trans ?_
  rw [show ((-1 : R[X]) ^ ((j : ℕ) + 1)) = C ((-1) ^ ((j : ℕ) + 1)) by simp, natDegree_C, zero_add]
  exact hf _

/-- The coefficients of `specPoly` at constant `c` have degree at most `S * d`, if the total
degrees of the `desym` of the coefficients of `P` are at most `S`. -/
private theorem natDegree_coeff_specPoly_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R)
    (d : ℕ) (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (S : ℕ)
    (hS : ∀ k ∈ range (m ! + 1), (desym m _ (hP k)).totalDegree ≤ S) (k : ℕ) :
    ((specPoly f (fun i => C (c i)) P hP).coeff k).natDegree ≤ S * d := by
  rw [coeff_specPoly]
  split_ifs with hk
  · exact (natDegree_eval_κ_le f c d hf _).trans (Nat.mul_le_mul_right _ (hS k hk))
  · simp

end GaloisResolvent

open GaloisResolvent in
/-- The resolvent coefficients and its discriminant have uniformly bounded degrees. -/
theorem exists_natDegree_resolvent_le (m d : ℕ) : ∃ D : ℕ, ∀ (R : Type*) [CommRing R]
    (f : R[X][X]) (c : Fin m → R), f.Monic → f.natDegree = m → (∀ j, (f.coeff j).natDegree ≤ d) →
      (∀ k, ((galoisResolvent f (fun i => C (c i))).coeff k).natDegree ≤ D) ∧
      (resolventDisc f (fun i => C (c i))).natDegree ≤ D := by
  classical
  let S₁ := ∑ k ∈ range (m ! + 1), (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree
  let S₂ := (desym m _ (isSymmetric_Δ m)).totalDegree
  refine ⟨(S₁ + S₂) * d, fun R _ f c _ _ hf => ⟨fun k => ?_, ?_⟩⟩
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₁ (fun k hk => ?_) k).trans ?_
    · exact Finset.single_le_sum (f := fun k => (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree)
        (fun _ _ => Nat.zero_le _) hk
    · nlinarith
  · rw [resolventDisc, resolventDiscPoly]
    refine (natDegree_eval_κ_le f c d hf _).trans ?_
    nlinarith

end Polynomial

end -- original noncomputable section

end CurveSource04

-- Source: StacksFrontier/FieldTheory/GaloisResolventFactors.lean
section CurveSource05
/-!
# Frobenius on resolvent factors

Choose coefficients satisfying `fr (c i) = c (τ i)` for each permutation `τ`. Galois orbits
of the labelled root tuples index the factors of every resolvent. In each orbit, the twists
fixing its factor form a conjugate of a Galois coset. The sum of their fixed-point counts is
the order of the Galois group because it acts transitively on the roots.
-/

open Polynomial Finset Nat

namespace OMA.KacQuasifree.H1

open Matrix

/-- Columns of the matrix are a basis of the solutions of the permutation Frobenius equation. -/
theorem exists_permutation_frobenius_basis {K : Type} [Field K] [IsAlgClosed K]
    {m q : ℕ} (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (τ : Equiv.Perm (Fin m)) :
    ∃ P : GL (Fin m) K, ∀ i j, F (P.val i j) = P.val (τ i) j := by
  let j : GL (Fin m) K :=
    { val := (τ⁻¹).permMatrix K
      inv := τ.permMatrix K
      val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
      inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one] }
  obtain ⟨P, _, hP⟩ := exists_basis_change_of_inner_frobenius hq F hF j
  refine ⟨P, fun i k => ?_⟩
  have h := congrFun (hP false (Pi.single k 1)) (τ i)
  change ((τ⁻¹).permMatrix K *ᵥ (F ∘ (P.val *ᵥ Pi.single k 1))) (τ i) =
    (P.val *ᵥ (F ∘ Pi.single k 1)) (τ i) at h
  have he : F ∘ (Pi.single k (1 : K)) = Pi.single k 1 := by
    funext l
    by_cases hl : l = k <;> simp [Pi.single, hl]
  simpa only [Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, he, Matrix.mulVec_single_one, Matrix.col_apply] using h

end OMA.KacQuasifree.H1

namespace Polynomial

namespace GaloisResolventFactors

private theorem map_minpoly_eq_prod_of_galoisOrbit_injective {F L : Type*} [Field F] [Field L]
    [Algebra F L] [IsGalois F L] [FiniteDimensional F L]
    (x : L) (hx : Function.Injective (fun g : Gal(L/F) => g x)) :
    (minpoly F x).map (algebraMap F L) = ∏ g : Gal(L/F), (X - C (g x)) := by
  classical
  let c := ConjRootClass.mk F x
  let e : Gal(L/F) ≃ c.carrier.toFinset := Equiv.ofBijective (fun g => ⟨g x, by
    simpa only [Set.mem_toFinset, ConjRootClass.mem_carrier, c, ConjRootClass.mk_eq_mk,
      isConjRoot_iff_exists_algEquiv] using (show ∃ h : Gal(L/F), h x = g x from ⟨g, rfl⟩)⟩) ⟨
    fun g h he => hx (congrArg Subtype.val he), by
      rintro ⟨y, hy⟩
      simp only [Set.mem_toFinset, ConjRootClass.mem_carrier, c, ConjRootClass.mk_eq_mk,
        isConjRoot_iff_exists_algEquiv] at hy
      obtain ⟨g, hg⟩ := hy
      exact ⟨g, Subtype.ext hg⟩⟩
  rw [← ConjRootClass.minpoly_mk, ConjRootClass.minpoly.map_eq_prod, ← Finset.prod_coe_sort]
  exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm

/-- Conjugating a permutation does not change its number of fixed points. -/
theorem card_fixed_conj {n : ℕ} (α ρ : Equiv.Perm (Fin n)) :
    (univ.filter fun i => (ρ⁻¹ * α * ρ) i = i).card = (univ.filter fun i => α i = i).card := by
  refine Finset.card_bij (fun i _ ↦ ρ i) (fun i hi ↦ ?_) (fun i _ j _ h ↦ ρ.injective h)
    (fun j hj ↦ ⟨ρ⁻¹ j, ?_, by simp⟩)
  · have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Equiv.Perm.mul_apply] using congrArg ρ hi'
  · have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, hj']

/-- **Twisted Burnside.** If a finite group acts transitively on `Fin n` (`n > 0`) through `σ`,
then for every permutation `π` the elements `π σ(h)` have `|H|` fixed points in total. -/
theorem sum_card_fixed_mul {H : Type*} [Group H] [Fintype H] {n : ℕ} (hn : 0 < n)
    (σ : H →* Equiv.Perm (Fin n)) (htrans : ∀ i j, ∃ h, σ h i = j) (π : Equiv.Perm (Fin n)) :
    ∑ h : H, (univ.filter fun i => (π * σ h) i = i).card = Fintype.card H := by
  classical
  have hfib : ∀ i j, n * (univ.filter fun h : H ↦ σ h i = j).card = Fintype.card H := by
    intro i j
    have hsize : ∀ j', (univ.filter fun h : H ↦ σ h i = j').card =
        (univ.filter fun h : H ↦ σ h i = i).card := by
      intro j'
      obtain ⟨g, hg⟩ := htrans i j'
      refine Finset.card_bij (fun h _ ↦ g⁻¹ * h) (fun h hh ↦ ?_) (fun a _ b _ hab ↦ ?_)
        (fun h hh ↦ ⟨g * h, ?_, by simp⟩)
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', ← hg, map_inv]
        simp [Equiv.Perm.inv_def]
      · simpa using hab
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', hg]
    have htot : ∑ j' : Fin n, (univ.filter fun h : H ↦ σ h i = j').card = Fintype.card H := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := fun h : H ↦ σ h i)
        (fun _ _ ↦ Finset.mem_univ _)]
    simp only [hsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    rw [hsize j, htot]
  have hswap : ∑ h : H, (univ.filter fun i ↦ (π * σ h) i = i).card =
      ∑ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
    congr
  rw [hswap]
  have : ∀ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card = Fintype.card H / n :=
    fun i ↦ by rw [← hfib i (π⁻¹ i), Nat.mul_div_cancel_left _ hn]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h0 := hfib ⟨0, hn⟩ ⟨0, hn⟩
  rw [← h0, Nat.mul_div_cancel_left _ hn]

variable {K : Type*} [Field K]

/-- An element `x` of `L` lies in the root set of `p` exactly when it is a root of the image of
`p` in `L[X]`. -/
theorem mem_rootSet_iff_mem_roots_map {F L : Type*} [Field F] [Field L] [Algebra F L]
    (p : F[X]) (x : L) : x ∈ p.rootSet L ↔ x ∈ (p.map (algebraMap F L)).roots := by
  classical
  rw [rootSet_def, Finset.mem_coe, aroots_def, Multiset.mem_toFinset]

/-- The roots of a monic separable `f ∈ K[X][Y]` in the splitting field of its image over `K(X)`,
labelled by `Fin m`. -/
theorem exists_roots_labelling {m : ℕ} (f : K[X][X]) (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ e : Fin m ≃ (f.map (algebraMap K[X] (FractionRing K[X]))).rootSet
        (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField,
      f.map (algebraMap K[X] (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField) =
        ∏ i, (X - C (e i : (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField)) := by
  classical
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  have hsplit : Splits (fF.map (algebraMap F L)) := SplittingField.splits fF
  have hfL : f.map (algebraMap K[X] L) = fF.map (algebraMap F L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmon : (f.map (algebraMap K[X] L)).Monic := hf.map _
  have hcard : Fintype.card (fF.rootSet L) = m := by
    rw [card_rootSet_eq_natDegree hsep hsplit, hf.natDegree_map, hm]
  let e : Fin m ≃ fF.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  have hnodup : (fF.map (algebraMap F L)).roots.Nodup := nodup_roots hsep.map
  rw [hfL, hsplit.eq_prod_roots_of_monic ((hf.map (algebraMap K[X] F)).map (algebraMap F L))]
  rw [show (fF.map (algebraMap F L)).roots = (fF.map (algebraMap F L)).roots.toFinset.val by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup], ← Finset.prod_eq_multiset_prod]
  refine (Finset.prod_bij (fun x hx ↦ e.symm ⟨x, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by simpa using congrArg (fun i ↦ ((e i : _) : L)) h)
    (fun i _ ↦ ⟨(e i : L), ?_, by simp⟩) (fun x hx ↦ by simp)).trans rfl
  · exact (mem_rootSet_iff_mem_roots_map fF x).mpr (Multiset.mem_toFinset.mp hx)
  · exact Multiset.mem_toFinset.mpr ((mem_rootSet_iff_mem_roots_map fF _).mp (e i).2)

section

open Matrix

private theorem exists_tuple_separating_moment {A L : Type*} [CommRing A] [Field L]
    (ψ : A →+* L) (hψ : Function.Injective ψ) {m : ℕ} {I : Type*} [Fintype I]
    (b : I → Fin m → L) (hb : Function.Injective b) (S : Finset A)
    (hS : m * (Fintype.card I ^ 2) < S.card) :
    ∃ a ∈ S, Function.Injective fun π : I =>
      ∑ i : Fin m, b π i * ψ a ^ (i : ℕ) := by
  classical
  let P (π ρ : I) : L[X] := ∑ i : Fin m, C (b π i - b ρ i) * X ^ (i : ℕ)
  have hP (π ρ : I) (h : ρ ≠ π) : P π ρ ≠ 0 := by
    intro hz
    apply h
    apply hb
    funext i
    have hc := congrArg (fun f : L[X] => f.coeff (i : ℕ)) hz
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, ← Fin.ext_iff,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_eq_zero] at hc
    exact hc.symm
  have hdeg (π ρ : I) : (P π ρ).natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le
  let D := ∏ π : I, ∏ ρ ∈ univ.erase π, P π ρ
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π _ =>
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => hP π ρ (Finset.mem_erase.mp hρ).1
  have hDdeg : D.natDegree ≤ m * (Fintype.card I ^ 2) := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun π _ =>
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun ρ _ => hdeg π ρ).trans
        (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans_eq ?_)
    simp [pow_two, mul_left_comm, mul_comm]
  obtain ⟨a, ha, hDa⟩ : ∃ a ∈ S, D.eval (ψ a) ≠ 0 := by
    by_contra! h
    have hsub : (S.image ψ).val ⊆ D.roots := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      exact (mem_roots hD).mpr (h a ha)
    have hcard := card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hψ] at hcard
    exact (not_le.mpr hS) (hcard.trans hDdeg)
  refine ⟨a, ha, fun π ρ heq => ?_⟩
  by_contra hne
  simp only [D, eval_prod] at hDa
  have h := (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hDa π (mem_univ _)))
    ρ (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)
  apply h
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
    Finset.sum_sub_distrib, heq, sub_self]

private theorem exists_separating_moment_of_basis {A L : Type*} [CommRing A] [Field L]
    (ψ : A →+* L) (hψ : Function.Injective ψ) {m : ℕ}
    (b : Fin m → L) (hb : Function.Injective b) (B : Matrix.GeneralLinearGroup (Fin m) L) (S : Finset A)
    (hS : m * (m.factorial ^ 2) < S.card) :
    ∃ a ∈ S, Function.Injective fun π : Equiv.Perm (Fin m) =>
      ∑ i : Fin m, (B.val *ᵥ fun j : Fin m => ψ a ^ (j : ℕ)) i * b (π i) := by
  let c (π : Equiv.Perm (Fin m)) := (b ∘ π) ᵥ* B.val
  have hc : Function.Injective c := by
    intro π ρ h
    have hh := congrArg (fun v => v ᵥ* B.inv) h
    simp only [c, vecMul_vecMul, B.val_inv, vecMul_one] at hh
    exact Equiv.ext fun i => hb (congrFun hh i)
  obtain ⟨a, ha, h⟩ := exists_tuple_separating_moment ψ hψ c hc S
    (by simpa only [Fintype.card_perm, Fintype.card_fin] using hS)
  refine ⟨a, ha, fun π ρ he => h ?_⟩
  have hdot (ξ : Equiv.Perm (Fin m)) :
      (∑ j : Fin m, c ξ j * ψ a ^ (j : ℕ)) =
        ∑ i : Fin m, (B.val *ᵥ fun j : Fin m => ψ a ^ (j : ℕ)) i * b (ξ i) := by
    change (c ξ ⬝ᵥ (fun j : Fin m => ψ a ^ (j : ℕ))) = _
    dsimp only [c]
    rw [← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Function.comp_apply, mul_comm (b _)]
  exact (hdot π).trans (he.trans (hdot ρ).symm)

end

open Matrix in
private theorem exists_twisted_resolvent_coefficients {K : Type} {R : Type*} [Field K] [IsAlgClosed K]
    [CommRing R] {m q : ℕ} (f : K[X][X]) (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (fr : K →+* K) (hq : 1 < q) (hfr : ∀ a : K, fr a = a ^ q)
    (α : R →+* K) (hα : Function.Injective α) (S : Finset R) (hS : m * (m !) ^ 2 < S.card)
    (hfix : ∀ a ∈ S, fr (α a) = α a) (τ : Equiv.Perm (Fin m)) :
    ∃ c : Fin m → K, (∀ i, fr (c i) = c (τ i)) ∧ resolventDisc f (C ∘ c) ≠ 0 := by
  classical
  obtain ⟨e, hb⟩ := exists_roots_labelling f hf hm hsep
  let F := FractionRing K[X]
  let L := (f.map (algebraMap K[X] F)).SplittingField
  let ψ := algebraMap K[X] L
  have hψ : Function.Injective ψ := by
    rw [show ψ = (algebraMap F L).comp (algebraMap K[X] F) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective K[X] F)
  let ι := ψ.comp (C.comp α)
  let b : Fin m → L := fun i => e i
  have hbinj : Function.Injective b := fun i j h => e.injective (Subtype.ext h)
  obtain ⟨P, hP⟩ := OMA.KacQuasifree.H1.exists_permutation_frobenius_basis fr hq hfr τ
  let B := Matrix.GeneralLinearGroup.map (ψ.comp C) P
  obtain ⟨a, ha, ht⟩ := exists_separating_moment_of_basis ι
    (hψ.comp (C_injective.comp hα)) b hbinj B S hS
  let c : Fin m → K := P.val.mulVec fun j : Fin m => α a ^ (j : ℕ)
  have hc (i : Fin m) : fr (c i) = c (τ i) := by
    simp only [c, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, hP, hfix a ha]
  have hBc (i : Fin m) : ψ (C (c i)) = (B.val.mulVec fun j : Fin m => ι a ^ (j : ℕ)) i := by
    let jmap := ψ.comp (C : K →+* K[X])
    change jmap (c i) = ((P.val.map jmap).mulVec _) i
    dsimp only [c]
    rw [jmap.map_mulVec]
    have hvec : (⇑jmap ∘ fun j : Fin m => α a ^ j.val) = (fun j : Fin m => ι a ^ j.val) := by
      funext j
      exact map_pow jmap (α a) j.val
    rw [hvec]
  refine ⟨c, hc, fun h => ?_⟩
  have hd := (galoisResolvent_spec f (C ∘ c) ψ b hb).2
  rw [h, map_zero] at hd
  apply (prod_ne_zero_iff.mpr fun π _ => prod_ne_zero_iff.mpr fun ρ hρ => ?_) hd.symm
  simp only [Function.comp_apply, hBc, sub_ne_zero]
  exact fun he => (mem_erase.mp hρ).1 (ht he).symm

/-- `L` with its `F`-algebra structure twisted by a ring endomorphism `tw` of `F`. -/
def TwistedField (F L : Type*) [Field F] [Field L] [Algebra F L] (_tw : F →+* F) : Type _ := L

/-- `TwistedField F L tw` is a field, namely `L`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Field (TwistedField F L tw) := inferInstanceAs (Field L)

/-- The `F`-algebra structure on `TwistedField F L tw` given by `algebraMap F L ∘ tw`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Algebra F (TwistedField F L tw) := ((algebraMap F L).comp tw).toAlgebra

/-- A ring endomorphism of `F` fixing `p` extends to the splitting field of `p`. -/
theorem exists_ringHom_extend {F L : Type*} [Field F] [Field L] [Algebra F L] (p : F[X])
    [IsSplittingField F L p] (tw : F →+* F) (hp : p.map tw = p) :
    ∃ σt : L →+* L, ∀ x, σt (algebraMap F L x) = algebraMap F L (tw x) := by
  have hspl : Splits (p.map (algebraMap F (TwistedField F L tw))) := by
    show Splits (p.map ((algebraMap F L).comp tw))
    rw [← Polynomial.map_map, hp]
    exact IsSplittingField.splits L p
  let l : L →ₐ[F] TwistedField F L tw := IsSplittingField.lift L p hspl
  exact ⟨l.toRingHom, fun x ↦ l.commutes x⟩

end GaloisResolventFactors

open GaloisResolventFactors in
open scoped Classical in
set_option maxHeartbeats 800000 in
/-- A resolvent for each permutation twist, indexed by a common set of geometric factors. -/
theorem exists_stable_resolvent_factors {K : Type*} [Field K] {m : ℕ} (f : K[X][X])
    (hf : f.Monic) (hm : f.natDegree = m) (hirr : Irreducible f)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (fr : K ≃+* K) (hfr : f.map (mapRingHom (fr : K →+* K)) = f)
    (c : Equiv.Perm (Fin m) → Fin m → K)
    (hc : ∀ τ i, fr (c τ i) = c τ (τ i))
    (hΔ : ∀ τ, resolventDisc f (C ∘ c τ) ≠ 0) :
    ∃ O : Finset K[X][X], ∃ Q : Equiv.Perm (Fin m) → K[X][X] → K[X][X],
      (∀ τ a, a ∈ O → (Q τ a).Monic ∧ Irreducible (Q τ a)) ∧
      (∀ τ, ∏ a ∈ O, Q τ a = galoisResolvent f (C ∘ c τ)) ∧
      (∀ τ a, a ∈ O → ∃ a' ∈ O, (Q τ a).map (mapRingHom (fr : K →+* K)) = Q τ a') ∧
      ∑ a ∈ O, (univ.filter fun τ => (Q τ a).map (mapRingHom (fr : K →+* K)) = Q τ a).card = m ! ∧
      ∑ a ∈ O, ∑ τ ∈ (univ.filter fun τ => (Q τ a).map (mapRingHom (fr : K →+* K)) = Q τ a),
        (univ.filter fun i => τ i = i).card = m ! := by
  classical
  let P := Equiv.Perm (Fin m)
  let c' (τ : P) : Fin m → K[X] := C ∘ c τ
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  set ψ := algebraMap K[X] L
  have hψ : Function.Injective ψ := by
    rw [show ψ = (algebraMap F L).comp (algebraMap K[X] F) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective K[X] F)
  have : IsGalois F L := IsGalois.of_separable_splitting_field hsep
  have hm0 : 0 < m := by
    rw [← hm]; exact Nat.pos_of_ne_zero fun h ↦ hirr.not_isUnit (by
      rw [eq_one_of_monic_natDegree_zero hf h]; exact isUnit_one)
  obtain ⟨e, hb⟩ := exists_roots_labelling f hf hm hsep
  set b : Fin m → L := fun i ↦ (e i : L)
  have hbinj : Function.Injective b := fun i j h ↦ e.injective (Subtype.ext h)
  have hirrF : Irreducible fF :=
    (hf.irreducible_iff_irreducible_map_fraction_map).mp hirr
  let G := fF.Gal
  have hbroot : ∀ i, b i ∈ fF.rootSet L := fun i ↦ (e i).2
  let σ : G →* Equiv.Perm (Fin m) :=
    (Equiv.permCongrHom e.symm).toMonoidHom.comp (MulAction.toPermHom G (fF.rootSet L))
  have hσ : ∀ g i, b (σ g i) = g (b i) := fun g i ↦ by
    simp [σ, b, Equiv.permCongrHom_coe, Equiv.permCongr_apply]; rfl
  have hσinj : Function.Injective σ := by
    intro g g' h
    refine Gal.ext fF fun x hx ↦ ?_
    have h1 := hσ g (e.symm ⟨x, hx⟩)
    have h2 := hσ g' (e.symm ⟨x, hx⟩)
    simp only [b, Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, h]
  have hroot : ∀ i, Polynomial.aeval (b i) fF = 0 := fun i ↦
    (Polynomial.mem_rootSet.mp (hbroot i)).2
  have htrans : ∀ i j, ∃ g, σ g i = j := by
    intro i j
    have hi := minpoly.eq_of_irreducible hirrF (hroot i)
    have hj := minpoly.eq_of_irreducible hirrF (hroot j)
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp (hj.symm.trans hi)
    exact ⟨g, hbinj ((hσ g i).trans hg)⟩
  let t (τ π : P) : L := ∑ i, ψ (c' τ i) * b (π i)
  have hgψ (g : G) (x : K[X]) : g (ψ x) = ψ x := by
    rw [IsScalarTower.algebraMap_apply K[X] F L]; exact g.commutes _
  have htg (g : G) (τ π : P) : g (t τ π) = t τ (σ g * π) := by
    simp only [t, map_sum, map_mul, hgψ]
    exact sum_congr rfl fun i _ => congrArg (ψ (c' τ i) * ·) (hσ g (π i)).symm
  have htinj (τ : P) : Function.Injective (t τ) := by
    intro π ρ h
    by_contra hne
    have hn := (map_ne_zero_iff ψ hψ).mpr (hΔ τ)
    rw [(galoisResolvent_spec f (c' τ) ψ b hb).2] at hn
    exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hn π (mem_univ _)) ρ
      (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)) (sub_eq_zero.mpr h)
  have hΦ (τ : P) : (galoisResolvent f (c' τ)).map ψ = ∏ π : P, (X - C (t τ π)) :=
    (galoisResolvent_spec f (c' τ) ψ b hb).1
  let frX : K[X] ≃+* K[X] := Polynomial.mapEquiv fr
  let frF : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv frX
  have hfrF : ∀ x : K[X], frF (algebraMap K[X] F x) = algebraMap K[X] F (frX x) :=
    fun x ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap frX x
  have hfF : fF.map (frF : F →+* F) = fF := by
    simp only [fF, Polynomial.map_map]
    have : (frF : F →+* F).comp (algebraMap K[X] F) =
        (algebraMap K[X] F).comp (frX : K[X] →+* K[X]) :=
      RingHom.ext hfrF
    rw [this, ← Polynomial.map_map]
    congr 1
  obtain ⟨σt, hσtF⟩ := exists_ringHom_extend (L := L) fF (frF : F →+* F) hfF
  have hσtψ : ∀ x : K[X], σt (ψ x) = ψ (frX x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L, hσtF]
    show algebraMap F L (frF (algebraMap K[X] F x)) = _
    rw [hfrF, ← IsScalarTower.algebraMap_apply]
  have hσtroot : ∀ i, σt (b i) ∈ fF.rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨(hf.map _).ne_zero, ?_⟩
    have h0 := hroot i
    rw [Polynomial.aeval_def] at h0 ⊢
    have hcomp : σt.comp (algebraMap F L) = (algebraMap F L).comp (frF : F →+* F) :=
      RingHom.ext hσtF
    have := congrArg σt h0
    rwa [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hfF] at this
  have hπinj : Function.Injective fun i ↦ e.symm ⟨σt (b i), hσtroot i⟩ := by
    intro i j h
    have := congrArg (fun x ↦ ((e x : fF.rootSet L) : L)) h
    simp only [Equiv.apply_symm_apply] at this
    exact hbinj (σt.injective this)
  let πσ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hπinj)
  have hσtb : ∀ i, σt (b i) = b (πσ i) := fun i ↦ by
    simp [πσ, b, Equiv.ofBijective_apply]
  have hσtt (τ π : P) : σt (t τ π) = t τ (πσ * π * τ⁻¹) := by
    simp only [t, map_sum, map_mul, hσtψ, hσtb]
    refine Fintype.sum_equiv τ _ _ fun i => ?_
    simp only [c', Function.comp_apply, frX, mapEquiv_apply, map_C, RingEquiv.coe_toRingHom, hc]
    change _ = ψ (C (c τ (τ i))) * b (πσ (π (τ.symm (τ i))))
    rw [τ.symm_apply_apply]
  have hint (τ π : P) : IsIntegral K[X] (t τ π) := ⟨_, galoisResolvent_monic f (c' τ), by
    rw [← Polynomial.eval_map, hΦ, eval_prod]
    exact prod_eq_zero (mem_univ π) (by simp)⟩
  have : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  let Ψ (τ π : P) : K[X][X] := minpoly K[X] (t τ π)
  have hmon (τ π : P) : (Ψ τ π).Monic := minpoly.monic (hint τ π)
  have hir (τ π : P) : Irreducible (Ψ τ π) :=
    (minpoly.prime_of_isIntegrallyClosed (hint τ π)).irreducible
  have hΨF (τ π : P) : (Ψ τ π).map (algebraMap K[X] F) = minpoly F (t τ π) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F (hint τ π)).symm
  have hΨL (τ π : P) : (Ψ τ π).map ψ = ∏ g : G, (X - C (t τ (σ g * π))) := by
    have hinj : Function.Injective fun g : G => g (t τ π) := fun g g' he =>
      hσinj (mul_right_cancel (htinj τ ((htg g τ π).symm.trans (he.trans (htg g' τ π)))))
    rw [show (Ψ τ π).map ψ = (minpoly F (t τ π)).map (algebraMap F L) by
      rw [← hΨF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq],
      map_minpoly_eq_prod_of_galoisOrbit_injective _ hinj]
    exact prod_congr rfl fun g _ => congrArg (fun x : L => X - C x) (htg (show G from g) τ π)
  have hfibre (τ π ρ : P) : Ψ τ ρ = Ψ τ π ↔ ∃ g : G, ρ = σ g * π := by
    constructor
    · intro h
      have h0 : ((Ψ τ π).map ψ).eval (t τ ρ) = 0 := by
        rw [← h, eval_map, ← aeval_def]; exact minpoly.aeval _ _
      rw [hΨL, eval_prod] at h0
      obtain ⟨g, -, hg⟩ := prod_eq_zero_iff.mp h0
      exact ⟨g, htinj τ (sub_eq_zero.mp (by simpa using hg))⟩
    · rintro ⟨g, rfl⟩
      simp only [Ψ, ← htg]
      exact minpoly.algEquiv_eq ((g : L ≃ₐ[F] L).restrictScalars K[X]) (t τ π)
  have hfibre_eq (π : P) : (univ.filter fun ρ => Ψ 1 ρ = Ψ 1 π) =
      univ.image fun g : G => σ g * π := by
    ext ρ
    simp [hfibre, eq_comm]
  have hinj (π : P) : Function.Injective fun g : G => σ g * π :=
    fun _ _ h => hσinj (mul_right_cancel h)
  let O := univ.image (Ψ 1)
  have hmem (π : P) : Ψ 1 π ∈ O := mem_image_of_mem _ (mem_univ π)
  have hex (a : K[X][X]) (ha : a ∈ O) : ∃ π, Ψ 1 π = a := by
    obtain ⟨π, -, hπ⟩ := mem_image.mp ha
    exact ⟨π, hπ⟩
  let rep (a : K[X][X]) : P := if ha : a ∈ O then Classical.choose (hex a ha) else 1
  have hrep (a) (ha : a ∈ O) : Ψ 1 (rep a) = a := by
    simp only [rep, dif_pos ha, Classical.choose_spec (hex a ha)]
  let Q (τ : P) (a : K[X][X]) := Ψ τ (rep a)
  have hQ (τ π : P) : Q τ (Ψ 1 π) = Ψ τ π :=
    (hfibre τ π _).mpr ((hfibre 1 π _).mp (hrep _ (hmem π)))
  have hconst (w : K[X][X] → ℕ) (hw : ∀ π : P, w (Ψ 1 π) = Fintype.card G) :
      ∑ a ∈ O, w a = m ! := by
    rw [← Fintype.card_fin m, ← Fintype.card_perm, ← Finset.card_univ,
      card_eq_sum_card_fiberwise (f := Ψ 1) (t := O) (fun π _ => hmem π)]
    apply sum_congr rfl
    intro a ha
    obtain ⟨π, rfl⟩ := hex a ha
    rw [hw π, hfibre_eq, card_image_of_injective _ (hinj π), Finset.card_univ]
  have hprod (τ : P) : ∏ a ∈ O, Q τ a = galoisResolvent f (c' τ) := by
    apply Polynomial.map_injective ψ hψ
    rw [Polynomial.map_prod, hΦ, ← prod_fiberwise_of_maps_to (g := Ψ 1) (t := O)
      (fun π _ => hmem π)]
    apply prod_congr rfl
    intro a ha
    obtain ⟨π, rfl⟩ := hex a ha
    rw [hQ, hΨL, hfibre_eq, prod_image fun g _ g' _ hg => hinj π hg]
  have hcomp : ψ.comp (frX : K[X] →+* K[X]) = σt.comp ψ := RingHom.ext fun x => (hσtψ x).symm
  have hmapF (τ π : P) : (Ψ τ π).map (frX : K[X] →+* K[X]) = Ψ τ (πσ * π * τ⁻¹) := by
    let ρ := πσ * π * τ⁻¹
    have hz : aeval (t τ ρ) ((Ψ τ π).map (frX : K[X] →+* K[X])) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hcomp, ← Polynomial.map_map,
        show t τ ρ = σt (t τ π) from (hσtt τ π).symm, eval_map_apply, eval_map, ← aeval_def,
        show aeval (t τ π) (Ψ τ π) = 0 from minpoly.aeval _ _, map_zero]
    have hi : Irreducible ((Ψ τ π).map (frX : K[X] →+* K[X])) :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv frX).toMulEquiv).mpr (hir τ π)
    exact (eq_of_monic_of_associated (hmon τ ρ) ((hmon τ π).map _)
      ((hir τ ρ).associated_of_dvd hi ((minpoly.isIntegrallyClosed_dvd_iff (hint τ ρ) _).mp hz))).symm
  have hT (π : P) : (univ.filter fun τ : P =>
      (Q τ (Ψ 1 π)).map (mapRingHom (fr : K →+* K)) = Q τ (Ψ 1 π)) =
        univ.image fun g : G => π⁻¹ * (σ g * (πσ * π)) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_image, hQ]
    change (Ψ τ π).map (frX : K[X] →+* K[X]) = Ψ τ π ↔ _
    rw [hmapF, eq_comm, hfibre]
    refine exists_congr fun g => ?_
    rw [← mul_assoc (σ g), eq_comm (a := π), mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
  have hTinj (π : P) : Function.Injective fun g : G => π⁻¹ * (σ g * (πσ * π)) := by
    intro g g' h
    simp only [mul_left_cancel_iff, mul_right_cancel_iff] at h
    exact hσinj h
  refine ⟨O, Q, fun τ a _ => ⟨hmon τ (rep a), hir τ (rep a)⟩, hprod, ?_, ?_, ?_⟩
  · intro τ a ha
    obtain ⟨π, rfl⟩ := hex a ha
    let ρ := πσ * π * τ⁻¹
    refine ⟨Ψ 1 ρ, hmem ρ, ?_⟩
    rw [hQ, hQ]
    exact hmapF τ π
  · refine hconst _ fun π => ?_
    rw [hT, card_image_of_injective _ (hTinj π), Finset.card_univ]
  · refine hconst _ fun π => ?_
    rw [hT, sum_image fun g _ g' _ hg => hTinj π hg, ← sum_card_fixed_mul hm0 σ htrans πσ]
    exact sum_congr rfl fun g _ => by
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using card_fixed_conj (πσ * σ g) (πσ * π)

end Polynomial

end CurveSource05

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolventPoints.lean
section CurveSource06
/-!
# Points of the factors of the Galois resolvent

Auxiliary facts for counting points on the factors of the Galois resolvent of a plane curve over
a finite field.

## Main results

* `FiniteField.exists_algebraMap_eq_of_pow_card_eq`: an element fixed by the `q`-power map lies
  in the image of the field with `q` elements.
* `Polynomial.Bivariate.WeightedDegreeLE.of_dvd`: a divisor of a nonzero polynomial of total
  degree at most `T` has total degree at most `T`.
* `Polynomial.Bivariate.existsUnique_factor_root`: over a point where the resolvent splits into
  distinct linear factors, each root lies on exactly one factor, and is a simple point of it.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate

/-- **Fixed points of the Frobenius are rational.** In an extension `L` of a finite field `F`
with `q` elements, an element `x` with `x ^ q = x` lies in the image of `F`. -/
theorem FiniteField.exists_algebraMap_eq_of_pow_card_eq {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {x : L} (hx : x ^ Fintype.card F = x) :
    ∃ a : F, algebraMap F L a = x := by
  classical
  by_contra hne
  push Not at hne
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set p : L[X] := X ^ q - X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  set S := Finset.univ.image (algebraMap F L)
  have hS : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ]
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h; exact hne a ha), hS] at hcard
  have := (Multiset.toFinset_card_le _).trans (card_roots' p)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow] at this
  omega

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- If `g` has weighted degree at most `T` for the weights `1` on `X` and `1` on `Y`, then the
total degree of `equivMvPolynomial R g` is at most `T`. -/
theorem totalDegree_equivMvPolynomial_le_of_weightedDegreeLE {g : R[X][Y]} {T : ℕ}
    (hg : WeightedDegreeLE 1 T g) : (equivMvPolynomial R g).totalDegree ≤ T := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hs' : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  have hcoeff := MvPolynomial.mem_support_iff.mp hs
  rw [hs', coeff_equivMvPolynomial] at hcoeff
  have hj : g.coeff (s 1) ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  have hi : s 0 ≤ (g.coeff (s 1)).natDegree := le_natDegree_of_ne_zero hcoeff
  have := hg (s 1) hj
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  omega

/-- A polynomial `g` has weighted degree, for the weights `1` on `X` and `1` on `Y`, at most the
total degree of `equivMvPolynomial R g`. -/
theorem weightedDegreeLE_one_totalDegree (g : R[X][Y]) :
    WeightedDegreeLE 1 (equivMvPolynomial R g).totalDegree g := fun j hj => by
  simpa using natDegree_coeff_add_le_totalDegree g j hj

/-- A divisor of a nonzero polynomial of total degree at most `T` has total degree at most
`T`. -/
theorem WeightedDegreeLE.of_dvd {K : Type*} [Field K] {Ψ Φ : K[X][X]} (hΦ : Φ ≠ 0) (h : Ψ ∣ Φ)
    {T : ℕ} (hT : WeightedDegreeLE 1 T Φ) : WeightedDegreeLE 1 T Ψ := by
  obtain ⟨Q, rfl⟩ := h
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hΦ
  have hΨ : Ψ ≠ 0 := left_ne_zero_of_mul hΦ
  have htot := totalDegree_equivMvPolynomial_le_of_weightedDegreeLE hT
  have hne : ∀ g : K[X][X], g ≠ 0 → equivMvPolynomial K g ≠ 0 := fun g hg => by
    rwa [ne_eq, map_eq_zero_iff _ (equivMvPolynomial K).injective]
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain (hne _ hΨ) (hne _ hQ)] at htot
  exact (weightedDegreeLE_one_totalDegree Ψ).mono (by omega)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

/-- **Each root lies on exactly one factor, simply.** If `∏_{Ψ ∈ 𝒪} Ψ = Φ` and the fibre of `Φ`
over `a` splits into distinct linear factors `X - t i`, then each `t i` is a root of exactly one
`Ψ(a, ·)`, and a simple one. -/
theorem existsUnique_factor_root {K : Type*} [Field K] {κ : Type*} {𝒪 : Finset κ} {Φ : K[X][X]}
    (Q : κ → K[X][X]) (hΦ : ∏ Ψ ∈ 𝒪, Q Ψ = Φ) {a : K} {ι : Type*} [Fintype ι] {t : ι → K}
    (ht : Function.Injective t) (hspl : Φ.map (evalRingHom a) = ∏ i, (X - C (t i))) (i : ι) :
    (∃! Ψ, Ψ ∈ 𝒪 ∧ (Q Ψ).evalEval a (t i) = 0) ∧
      ∀ Ψ ∈ 𝒪, (Q Ψ).evalEval a (t i) = 0 → (derivative (Q Ψ)).evalEval a (t i) ≠ 0 := by
  classical
  set P : κ → K[X] := fun Ψ => (Q Ψ).map (evalRingHom a)
  have hprod : ∏ Ψ ∈ 𝒪, P Ψ = ∏ j, (X - C (t j)) := by
    rw [← hspl, ← hΦ, Polynomial.map_prod]
  have hne : ∏ j, (X - C (t j)) ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
  have hPne : ∀ Ψ ∈ 𝒪, P Ψ ≠ 0 := fun Ψ hΨ h =>
    hne (hprod ▸ Finset.prod_eq_zero hΨ h)
  -- multiplicities add up to one
  have hmult_prod : ∀ (s : Finset κ), s ⊆ 𝒪 →
      (∏ Ψ ∈ s, P Ψ).rootMultiplicity (t i) = ∑ Ψ ∈ s, (P Ψ).rootMultiplicity (t i) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert Ψ s hΨ ih =>
      have hs' : s ⊆ 𝒪 := (Finset.subset_insert _ _).trans hs
      rw [Finset.prod_insert hΨ, Finset.sum_insert hΨ, rootMultiplicity_mul, ih hs']
      exact mul_ne_zero (hPne Ψ (hs (Finset.mem_insert_self _ _)))
        (Finset.prod_ne_zero_iff.mpr fun Ψ' h => hPne Ψ' (hs' h))
  have hone : ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) = 1 := by
    rw [← hmult_prod 𝒪 subset_rfl, hprod, ← count_roots, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun j => X - C (t j)) =
        (Finset.univ.val.map t).map (fun x => X - C x) by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
    rw [Multiset.count_eq_one_of_mem (Multiset.Nodup.map ht Finset.univ.nodup)
      (Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  have hroot : ∀ Ψ, (Q Ψ).evalEval a (t i) = 0 ↔ (P Ψ).IsRoot (t i) := fun Ψ => by
    rw [IsRoot, map_evalRingHom_eval]
  refine ⟨?_, fun Ψ hΨ h0 h1 => ?_⟩
  · obtain ⟨Ψ, hΨ, hpos⟩ : ∃ Ψ ∈ 𝒪, 0 < (P Ψ).rootMultiplicity (t i) := by
      by_contra! h
      rw [Finset.sum_eq_zero fun Ψ hΨ => Nat.le_zero.mp (h Ψ hΨ)] at hone
      exact zero_ne_one hone
    refine ⟨Ψ, ⟨hΨ, (hroot Ψ).mpr ((rootMultiplicity_pos (hPne Ψ hΨ)).mp hpos)⟩, ?_⟩
    rintro Ψ' ⟨hΨ', h'⟩
    by_contra hne'
    have h1 : 0 < (P Ψ').rootMultiplicity (t i) :=
      (rootMultiplicity_pos (hPne Ψ' hΨ')).mpr ((hroot Ψ').mp h')
    have : (P Ψ).rootMultiplicity (t i) + (P Ψ').rootMultiplicity (t i) ≤
        ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) := by
      rw [← Finset.sum_pair (f := fun Ψ => (P Ψ).rootMultiplicity (t i)) (Ne.symm hne')]
      exact Finset.sum_le_sum_of_subset (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hΨ
        · rw [Finset.mem_singleton.mp hx]; exact hΨ')
    omega
  · have hlt : 1 < (P Ψ).rootMultiplicity (t i) := by
      rw [one_lt_rootMultiplicity_iff_isRoot (hPne Ψ hΨ)]
      refine ⟨(hroot Ψ).mp h0, ?_⟩
      rw [IsRoot, show derivative (P Ψ) = (derivative (Q Ψ)).map (evalRingHom a) from
        derivative_map _ _, map_evalRingHom_eval]
      exact h1
    have := Finset.single_le_sum (f := fun Ψ => (P Ψ).rootMultiplicity (t i))
      (fun _ _ => Nat.zero_le _) hΨ
    omega

end Polynomial.Bivariate

end CurveSource06

-- Source: StacksFrontier/RingTheory/Polynomial/CurveDerivation.lean
section CurveSource07

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

section Branch

variable {K : Type*} [Field K]

/-- Evaluation of a bivariate polynomial along the power-series curve `s ↦ (a + s, β)`. -/
noncomputable def branchEval (a : K) (β : PowerSeries K) : K[X][Y] →+* PowerSeries K :=
  (eval₂RingHom (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom β)

/-- `branchEval a β g` is `g`, with `a + s` substituted for `X`, evaluated at `Y = β`. -/
theorem branchEval_apply (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    branchEval a β g =
      (g.map (aeval (R := K)
        (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β := by
  rw [branchEval, coe_eval₂RingHom, eval_map]

/-- Evaluation along a branch commutes with scalar multiplication by `K`. -/
theorem branchEval_smul (a : K) (β : PowerSeries K) (c : K) (g : K[X][Y]) :
    branchEval a β (c • g) = c • branchEval a β g := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  simp [branchEval, Polynomial.algebraMap_apply]

end Branch

end Polynomial.Bivariate

end CurveSource07

-- Source: StacksFrontier/RingTheory/Polynomial/PowerSeriesBranch.lean
section CurveSource08
/-!
# Power series branches of a plane curve and the multiplicity zero count

Let `Ψ ∈ K[X][Y]` be monic in `Y`. At a point `(a, b)` of the curve `Ψ = 0` where `∂Ψ/∂Y` does not
vanish, Hensel's lemma in `K⟦s⟧` gives a branch: a power series `β(s)` with `β(0) = b` and
`Ψ(a + s, β(s)) = 0`. The order of vanishing of a second polynomial `g` along such branches is
controlled by the resultant: summed over finitely many branches through distinct points, the
orders of `g(a + s, β(s))` are at most the `X`-degree of `Res_Y(Ψ, g)`.

## Main results

* `Polynomial.exists_powerSeries_root_of_simple_root`: the branch through a simple point.
* `Polynomial.order_aeval_C_add_X`: the order of `r(a + s)` is the multiplicity of the root `a`.
* `Polynomial.sum_order_le_rootMultiplicity_resultant`: the branches over one value of `X`.
* `Polynomial.sum_order_le_natDegree_resultant`: the multiplicity zero count.
-/

open Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The constant coefficient of `r(a + s)` is `r(a)`, as an equality of ring homomorphisms. -/
private theorem constantCoeff_comp_aeval_C_add_X (a : K) :
    PowerSeries.constantCoeff.comp
      (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom =
      evalRingHom a := by
  ext <;> simp

/-- The constant coefficient of `Ψ(a + s, β(s))` is `Ψ(a, β(0))`. -/
theorem constantCoeff_eval_map_aeval_C_add_X (Ψ : K[X][X]) (a : K) (β : PowerSeries K) :
    PowerSeries.constantCoeff
        ((Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β) =
      Ψ.evalEval a (PowerSeries.constantCoeff β) := by
  rw [eval_map, hom_eval₂, constantCoeff_comp_aeval_C_add_X, eval₂_evalRingHom]

/-- **Hensel's lemma along a branch.** If `b` is a simple root of `Ψ(a, Y)` for `Ψ ∈ K[X][Y]`
monic in `Y`, then there is a power series `β(s)` with `β(0) = b` and `Ψ(a + s, β(s)) = 0`. -/
theorem exists_powerSeries_root_of_simple_root {Ψ : K[X][X]} (hΨ : Ψ.Monic) {a b : K}
    (h0 : Ψ.evalEval a b = 0) (h1 : (derivative Ψ).evalEval a b ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧
      (Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β = 0 := by
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  have hmon : (Ψ.map φ).Monic := hΨ.map φ
  have hc : ∀ f : K[X][X], PowerSeries.constantCoeff ((f.map φ).eval (PowerSeries.C b)) =
      f.evalEval a b := fun f => by
    rw [constantCoeff_eval_map_aeval_C_add_X]; simp
  have hmem : (Ψ.map φ).eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hc, h0]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((Ψ.map φ).derivative.eval (PowerSeries.C b))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, hc]
    exact h1.isUnit
  obtain ⟨β, hβ, hβb⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Ψ.map φ) hmon (PowerSeries.C b) hmem hunit
  refine ⟨β, ?_, hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hβb

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The order at `s = 0` of `r(a + s)` is the multiplicity of `a` as a root of `r`. -/
theorem order_aeval_C_add_X {r : K[X]} (hr : r ≠ 0) (a : K) :
    (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K) r).order =
      r.rootMultiplicity a := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hq0 : q.eval a ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, PowerSeries.order_mul, map_sub, aeval_X, aeval_C,
    show (PowerSeries.C a + PowerSeries.X : PowerSeries K) -
      algebraMap K (PowerSeries K) a = PowerSeries.X by simp,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_unit, add_zero]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K) q) = q.eval a :=
    RingHom.congr_fun (constantCoeff_comp_aeval_C_add_X a) q
  rw [h]; exact hq0.isUnit

/-- The multiplicities of finitely many roots of a nonzero polynomial add up to at most its
degree. -/
theorem sum_rootMultiplicity_le_natDegree {p : K[X]} (hp : p ≠ 0) (A : Finset K) :
    ∑ a ∈ A, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ A, p.rootMultiplicity a = ∑ a ∈ A, p.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ A ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
        exact Multiset.count_eq_zero.mpr (by simpa using ha)
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- **The branches over one point.** Fix `a`. If the power series `β t` for `t ∈ T` are pairwise
distinct roots of `Ψ(a + s, Y)`, then the orders of `g(a + s, β t)` add up to at most the
multiplicity of `a` as a root of `Res_Y(Ψ, g)`. -/
theorem sum_order_le_rootMultiplicity_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (hres : resultant Ψ g ≠ 0) (a : K) (T : Finset (PowerSeries K))
    (hT : ∀ t ∈ T,
      (Ψ.map (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t
        = 0) :
    ∑ t ∈ T, ((g.map (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order ≤
        ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
  classical
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  set Ψa := Ψ.map φ
  set ga := g.map φ
  have hΨa : Ψa.Monic := hΨ.map φ
  have hΨa0 : Ψa ≠ 0 := hΨa.ne_zero
  have hle : T.val ≤ Ψa.roots :=
    (Multiset.le_iff_subset T.nodup).mpr fun t ht =>
      (mem_roots hΨa0).mpr (hT t (Finset.mem_def.mpr ht))
  obtain ⟨H, hH⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hΨa0 T.val).mpr hle
  set Pr : (PowerSeries K)[X] := ∏ t ∈ T, (X - C t)
  have hPr : (T.val.map fun t => X - C t).prod = Pr := rfl
  rw [hPr] at hH
  have hPrm : Pr.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hHm : H.Monic := hPrm.of_mul_monic_left (hH ▸ hΨa)
  have hdeg : Ψ.natDegree = Pr.natDegree + H.natDegree := by
    rw [← hΨ.natDegree_map φ, ← hPrm.natDegree_mul hHm, ← hH]
  have hga : ga.natDegree ≤ g.natDegree := natDegree_map_le
  have hφres : φ (resultant Ψ g) =
      (∏ t ∈ T, ga.eval t) * resultant H ga H.natDegree g.natDegree := by
    rw [resultant, ← resultant, ← resultant_map_map, hdeg]
    show Ψa.resultant ga _ _ = _
    rw [hH, resultant_mul_left _ _ _ _ hga,
      resultant_prod_left _ _ _ _ (by simp [leadingCoeff_X_sub_C]) hga]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [natDegree_X_sub_C, ← pow_one (X - C t), resultant_X_sub_C_pow_left _ _ _ _ hga, pow_one]
  have hord := order_aeval_C_add_X hres a
  rw [← hord]
  show _ ≤ (φ (resultant Ψ g)).order
  rw [hφres, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add

/-- **The multiplicity zero count.** Let `Ψ ∈ K[X][Y]` be monic in `Y`, and let `S` be a finite set
of points `P = (P.1, P.2)` together with power series branches `β P` through them, i.e. roots of
`Ψ(P.1 + s, Y)` with `β P (0) = P.2`. Then the orders of vanishing of `g(P.1 + s, β P(s))` add up
to at most the `X`-degree of the resultant `Res_Y(Ψ, g)`, provided it is nonzero. -/
theorem sum_order_le_natDegree_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (S : Finset (K × K)) (β : K × K → PowerSeries K)
    (hβ : ∀ P ∈ S, PowerSeries.constantCoeff (β P) = P.2 ∧
      (Ψ.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P) = 0)
    (hres : resultant Ψ g ≠ 0) :
    ∑ P ∈ S, ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
      (β P)).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  classical
  set A := S.image Prod.fst
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := A)
    (fun P hP => Finset.mem_image_of_mem _ hP)]
  calc ∑ a ∈ A, ∑ P ∈ S with P.1 = a,
        ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
          (β P)).order
      ≤ ∑ a ∈ A, ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hinj : Set.InjOn β (S.filter fun P => P.1 = a) := by
          intro P hP P' hP' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hP hP'
          have h2 : P.2 = P'.2 := by rw [← (hβ P hP.1).1, ← (hβ P' hP'.1).1, h]
          exact Prod.ext (hP.2.trans hP'.2.symm) h2
        rw [Finset.sum_congr rfl (g := fun P => ((g.map (aeval (R := K)
          (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P)).order)
          (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          ← Finset.sum_image (f := fun t => ((g.map (aeval (R := K)
            (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order) hinj]
        refine sum_order_le_rootMultiplicity_resultant hΨ hres a _ fun t ht => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hPS, rfl⟩ := Finset.mem_filter.mp hP
        exact (hβ P hPS).2
    _ = ((∑ a ∈ A, (resultant Ψ g).rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
        exact_mod_cast sum_rootMultiplicity_le_natDegree hres A

end Polynomial

end CurveSource08

-- Source: StacksFrontier/RingTheory/Polynomial/ResultantWeightedDegree.lean
section CurveSource09
/-!
# A weighted degree bound for the resultant

For `Ψ, g ∈ R[X][Y]`, give `Y` the weight `w`. If every monomial of `Ψ` has weighted degree at most
`w · deg_Y Ψ` and every monomial of `g` has weighted degree at most `n`, then the resultant
`Res_Y(Ψ, g) ∈ R[X]` has degree at most `deg_Y Ψ · n`. The proof bounds the degree of each entry of
the Sylvester matrix by a row weight plus a column weight, and the determinant by their sums.

## Main results

* `Polynomial.natDegree_det_le_of_natDegree_le_add`: if the entries of a matrix of polynomials
  satisfy `deg M i j ≤ a i + b j`, the determinant has degree at most `∑ a + ∑ b`.
* `Polynomial.natDegree_resultant_le_of_weightedDegree_le`: the weighted degree bound.
-/

open Polynomial

namespace Polynomial

/-- If every nonzero entry `M i j` of a square matrix of polynomials has degree at most
`a i + b j`, then the determinant has degree at most `∑ i, a i + ∑ j, b j`. -/
theorem natDegree_det_le_of_natDegree_le_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R[X]) (a b : ι → ℤ)
    (hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) ≤ a i + b j) :
    M.det.natDegree ≤ (∑ i, a i + ∑ j, b j).toNat := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h, natDegree_zero]
    exact Nat.zero_le _
  push Not at h0
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ((∑ i, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ ∑ i, a i + ∑ j, b j := by
    push_cast
    calc ∑ i, ((M (σ i) i).natDegree : ℤ) ≤ ∑ i, (a (σ i) + b i) :=
          Finset.sum_le_sum fun i _ => hM _ _ (h0 i)
      _ = ∑ i, a i + ∑ j, b j := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  omega

end Polynomial

namespace Polynomial

/-- **Weighted degree bound for the resultant.** Let `Ψ, g ∈ R[X][Y]`. If the coefficient of `Yⁱ`
in `Ψ` has `X`-degree at most `w (deg_Y Ψ - i)` and that of `Yʲ` in `g` has `X`-degree at most
`n - w j`, then `Res_Y(Ψ, g)` has `X`-degree at most `deg_Y Ψ * n`. -/
theorem natDegree_resultant_le_of_weightedDegree_le {R : Type*} [CommRing R] {Ψ g : R[X][X]}
    (hΨ : Ψ.Monic) {w n : ℕ}
    (hΨw : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree)
    (hgw : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n) :
    (resultant Ψ g).natDegree ≤ Ψ.natDegree * n := by
  classical
  set m := Ψ.natDegree
  set k := g.natDegree
  let a : Fin (m + k) → ℤ := fun i => -((w : ℤ) * (i : ℕ))
  let b : Fin (m + k) → ℤ := fun j => j.addCases (fun j₁ => (n : ℤ) + w * (j₁ : ℕ))
    (fun j₁ => (w : ℤ) * m + w * (j₁ : ℕ))
  have hbound := natDegree_det_le_of_natDegree_le_add (sylvester Ψ g m k) a b ?_
  · refine hbound.trans (le_of_eq ?_)
    have hsum : ∑ i, a i + ∑ j, b j = ((m * n : ℕ) : ℤ) := by
      simp [a, b, Fin.sum_univ_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]; exact Int.toNat_natCast _
  · have key : ∀ (p : R[X][X]) (c d : ℕ), (∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + w * j ≤ c) →
        ∀ i j : ℕ, (if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0) ≠ 0 →
          ((if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0).natDegree : ℤ) ≤
            -(w * i) + (c + w * j) := by
      intro p c d hp i j hij
      split_ifs at hij ⊢ with hi
      · have h' := hp _ hij
        zify [hi.1] at h'
        linarith
      · exact absurd rfl hij
    intro i j hij
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, b, a] at hij ⊢
      exact key g n k hgw _ _ hij
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, b, a] at hij ⊢
      exact key Ψ (w * m) m hΨw _ _ hij

end Polynomial

end CurveSource09

-- Source: StacksFrontier/RingTheory/PowerSeries/FrobeniusIndependence.lean
section CurveSource11

namespace PowerSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Divide the coefficient series by their common initial power of `X`, then
reduce the relation modulo `X ^ p ^ a`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (a : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U]
    (hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧}
    (hy : LinearIndependent K y) {u : ι → K⟦X⟧} (hu : ∀ i, u i ∈ U)
    (h : ∑ i, u i * y i ^ p ^ a = 0) (i : ι) : u i = 0 := by
  classical
  let : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  let b := Module.finBasis K U
  let c j i := b.repr ⟨u i, hu i⟩ j
  let e j := (b j).1
  let fr := iterateFrobeniusEquiv K p a
  let z j : K⟦X⟧ := ∑ i, fr.symm (c j i) • y i
  have hrepr (i : ι) : ∑ j, c j i • e j = u i := by
    simpa only [e, c, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr (⟨u i, hu i⟩ : U))
  by_contra hi
  have hex : ∃ r : ℕ, ∃ j, z j ≠ 0 ∧ (z j).order = r := by
    by_contra! hnone
    have hz j : z j = 0 := by
      by_contra hj
      exact hnone (z j).order.toNat j hj (ENat.coe_toNat (order_eq_top.not.mpr hj)).symm
    have hc j : c j i = 0 := by
      simpa only [map_eq_zero_iff _ fr.symm.injective] using
        (Fintype.linearIndependent_iff.mp hy) (fun i => fr.symm (c j i)) (hz j) i
    exact hi (by simpa [hc] using (hrepr i).symm)
  let r := Nat.find hex
  obtain ⟨j₀, hj₀, hr⟩ := Nat.find_spec hex
  have hdvd j : X ^ r ∣ z j := by
    by_cases hz : z j = 0
    · exact hz.symm ▸ dvd_zero _
    · have ho := ENat.coe_toNat (order_eq_top.not.mpr hz)
      have hmin : r ≤ (z j).order.toNat := Nat.find_min' hex ⟨j, hz, ho.symm⟩
      exact (pow_dvd_pow X hmin).trans X_pow_order_dvd
  choose z' hz' using hdvd
  have hconst : constantCoeff (z' j₀) ≠ 0 := by
    rw [hz' j₀, order_mul, order_X_pow] at hr
    have hfin : (z' j₀).order ≠ ⊤ := by intro ht; simp [ht] at hr
    rw [← ENat.coe_toNat hfin, ← Nat.cast_add, ENat.coe_inj] at hr
    exact fun h => by
      have hz := order_ne_zero_iff_constCoeff_eq_zero.mpr h
      rw [← ENat.coe_toNat hfin, show (z' j₀).order.toNat = 0 by omega, Nat.cast_zero] at hz
      exact hz rfl
  have hpow j : z j ^ p ^ a = ∑ i, c j i • y i ^ p ^ a := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
    congr 1
    simpa only [fr, iterateFrobeniusEquiv_def] using fr.apply_symm_apply (c j i)
  have hzsum : ∑ j, e j * z j ^ p ^ a = 0 := by
    calc
      _ = ∑ i, (∑ j, c j i • e j) * y i ^ p ^ a := by
        simp only [hpow, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
        exact Finset.sum_comm
      _ = 0 := by simpa only [hrepr] using h
  have hz'sum : ∑ j, e j * z' j ^ p ^ a = 0 := by
    simp only [hz', mul_pow, mul_left_comm (e _), ← Finset.mul_sum] at hzsum
    exact (mul_eq_zero.mp hzsum).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  let w := ∑ j, constantCoeff (z' j) ^ p ^ a • e j
  have hwU : w ∈ U := U.sum_mem fun j _ => U.smul_mem _ (b j).2
  have hwdvd : X ^ p ^ a ∣ w := by
    have hs : X ^ p ^ a ∣ ∑ j, e j * ((C (constantCoeff (z' j))) ^ p ^ a - z' j ^ p ^ a) := by
      refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
      rw [← sub_pow_char_pow]
      exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) _
    convert hs using 1
    simp only [mul_sub, Finset.sum_sub_distrib, hz'sum, sub_zero, ← map_pow]
    exact Finset.sum_congr rfl fun j _ => by rw [map_pow, smul_eq_C_mul, mul_comm]
  have hw : w = 0 := by
    by_contra hne
    exact (not_le_of_gt (hU w hwU hne)) (nat_le_order w _ (X_pow_dvd_iff.mp hwdvd))
  have hw' : ∑ j, constantCoeff (z' j) ^ p ^ a • b j = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hw
  exact (pow_ne_zero _ hconst) (Fintype.linearIndependent_iff.mp b.linearIndependent _ hw' j₀)

end PowerSeries

end CurveSource11

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovUpperBound.lean
section CurveSource12

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If the power series `β` has constant coefficient `b`, then the constant coefficient of
`branchEval a β g` is the value `g(a, b)`. -/
theorem constantCoeff_branchEval {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (g : K[X][Y]) :
    PowerSeries.constantCoeff (branchEval a β g) = g.evalEval a b := by
  rw [branchEval_apply, constantCoeff_eval_map_aeval_C_add_X, hβ0]

section Auxiliary

/-- Elements of the span of monomials `Xⁱ Yʲ` with `j < m` and `i + w j ≤ n` have `Y`-degree
`< m` and weighted degree `≤ n`. -/
theorem degree_lt_and_weightedDegreeLE_of_mem_span {ι : Type*} {f : ι → ℕ × ℕ} {m w n : ℕ}
    (hf : ∀ i, (f i).2 < m ∧ (f i).1 + w * (f i).2 ≤ n) {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun i => (monomialXY (f i) : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w n h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, WeightedDegreeLE.monomialXY (hf i).2⟩
    simp only [monomialXY]
    rw [degree_C_mul_X_pow _ (pow_ne_zero _ X_ne_zero)]
    exact_mod_cast (hf i).1
  | zero => exact ⟨by simp, WeightedDegreeLE.zero⟩
  | add x y _ _ hx hy => exact ⟨(degree_add_le _ _).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨(degree_smul_le _ _).trans_lt hx.1, hx.2.smul c⟩

/-- Monomials attached to an injective family of exponents are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero' {ι : Type*} [Fintype ι] {f : ι → ℕ × ℕ}
    (hf : Function.Injective f) {c : ι → K}
    (h : ∑ i, c i • (monomialXY (f i) : K[X][Y]) = 0) (i : ι) : c i = 0 := by
  classical
  have := congrArg (fun g : K[X][Y] => (g.coeff (f i).2).coeff (f i).1) h
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, Prod.mk.eta,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
  rwa [Finset.sum_eq_single i (fun j _ hj => if_neg (hf.ne hj)) (by simp), if_pos rfl] at this

/-- A monic irreducible `Ψ ∈ K[X][Y]` with `∂Ψ/∂Y ≠ 0` over an algebraically closed field has a
point where `∂Ψ/∂Y` does not vanish. -/
theorem exists_simple_point [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic) (hirr : Irreducible Ψ)
    (hder : derivative Ψ ≠ 0) :
    ∃ a b : K, Ψ.evalEval a b = 0 ∧ (derivative Ψ).evalEval a b ≠ 0 := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hres := resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hndvd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (resultant Ψ (derivative Ψ)).roots.toFinset
  have hra : (resultant Ψ (derivative Ψ)).eval a ≠ 0 := fun h0 =>
    ha (Multiset.mem_toFinset.mpr ((mem_roots hres).mpr h0))
  have hmon : (Ψ.map (evalRingHom a)).Monic := hΨ.map _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Ψ.map (evalRingHom a))
    (by rw [degree_eq_natDegree hmon.ne_zero, hΨ.natDegree_map]; exact_mod_cast hdeg)
  have hb' : Ψ.evalEval a b = 0 := by rwa [IsRoot, map_evalRingHom_eval] at hb
  refine ⟨a, b, hb', fun h1 => hra ?_⟩
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Ψ (derivative Ψ) le_rfl le_rfl
    (Or.inl hdeg)
  have := congrArg (evalEval a b) huv
  simpa [evalEval_add, evalEval_mul, evalEval_C, hb', h1] using this.symm

/-- Along a branch of `Ψ = 0`, a polynomial `g` with `Res_Y(Ψ, g) ≠ 0` vanishes to order at most
`deg Res_Y(Ψ, g)`. -/
theorem order_branchEval_le {Ψ g : K[X][Y]} (hΨ : Ψ.Monic) {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (hβ : branchEval a β Ψ = 0)
    (hres : resultant Ψ g ≠ 0) :
    (branchEval a β g).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  have := sum_order_le_natDegree_resultant hΨ {(a, b)} (fun _ => β)
    (fun P hP => by
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨hβ0, by rw [← branchEval_apply]; exact hβ⟩) hres
  simpa [branchEval_apply] using this

end Auxiliary

section Construction

/-- The monomial `Xⁱ Yʲ` indexed by `(i, j) ∈ Fin (A + 1) × Fin m`. -/
noncomputable abbrev monoFin {A m : ℕ} (x : Fin (A + 1) × Fin m) : K[X][Y] :=
  monomialXY ((x.1 : ℕ), (x.2 : ℕ))

/-- The map `Fin (A + 1) × Fin m → ℕ × ℕ` taking `(i, j)` to `((i : ℕ), (j : ℕ))` is injective. -/
theorem injective_val_prod {A m : ℕ} :
    Function.Injective fun x : Fin (A + 1) × Fin m => ((x.1 : ℕ), (x.2 : ℕ)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The exponents of a `monoFin` monomial satisfy `i + w j ≤ A + w (m - 1)`. -/
private theorem fin_add_mul_le {A m : ℕ} (w : ℕ) (x : Fin (A + 1) × Fin m) :
    (x.1 : ℕ) + w * (x.2 : ℕ) ≤ A + w * (m - 1) := by
  have := x.1.2; have := x.2.2
  have : w * (x.2 : ℕ) ≤ w * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Elements of the span of the `monoFin` monomials have `Y`-degree `< m` and weighted degree
`≤ A + w (m - 1)`. -/
private theorem degree_lt_and_weightedDegreeLE_of_mem_span_monoFin {A m : ℕ} (w : ℕ)
    {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun x : Fin (A + 1) × Fin m => (monoFin x : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w (A + w * (m - 1)) h :=
  degree_lt_and_weightedDegreeLE_of_mem_span (f := fun x : Fin (A + 1) × Fin m => (x.1.1, x.2.1))
    (fun x => ⟨x.2.2, fin_add_mul_le w x⟩) hh

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 2000000 in
private theorem exists_square_auxiliary {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {m w : ℕ}
    (hm : Ψ.natDegree = m) (hm0 : 0 < m) (hΨw : WeightedDegreeLE w (w * m) Ψ)
    {a aV aW : ℕ}
    (hcount : m * (p ^ a * (aV + w * (m - 1)) + (aW + w * (m - 1)) + 1) <
      (m * (aW + 1)) * (m * (aV + 1))) :
    ∃ v : Fin (aW + 1) × Fin m → K[X][Y],
      (∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β)) ∧
      (∃ ι, v ι ≠ 0) ∧
      Ψ ∣ ∑ ι, (v ι) ^ p ^ a * monoFin ι := by
  classical
  set N := p ^ a * (aV + w * (m - 1)) + (aW + w * (m - 1))
  let Indices := (Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m)
  let vec (x : Indices) : K[X][Y] :=
    monoFin x.2 ^ p ^ a * monoFin x.1
  let M : Submodule K K[X][Y] := Submodule.span K
    (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) : Finset K[X][Y]) :
      Set K[X][Y])
  let L₀ : (Indices → K) →ₗ[K] K[X][Y] :=
    ((modByMonicHom Ψ).restrictScalars K) ∘ₗ ∑ x, (LinearMap.proj x).smulRight (vec x)
  have hL₀ (d : Indices → K) : L₀ d = (∑ x, d x • vec x) %ₘ Ψ := by
    simp [L₀, modByMonicHom]
  have hvec (x : Indices) : WeightedDegreeLE w N (vec x) :=
    ((WeightedDegreeLE.monomialXY (R := K) (fin_add_mul_le w x.2)).pow (p ^ a)).mul
      (WeightedDegreeLE.monomialXY (fin_add_mul_le w x.1))
  have hmem (d : Indices → K) : L₀ d ∈ M := by
    rw [hL₀]
    have hsum : WeightedDegreeLE w N (∑ x, d x • vec x) :=
      WeightedDegreeLE.sum _ fun x _ => (hvec x).smul _
    have hred := WeightedDegreeLE.modByMonic hΨ (hm ▸ hΨw) hsum
    have hΨ1 : Ψ ≠ 1 := fun h => by rw [h, natDegree_one] at hm; omega
    exact mem_span_monomialXY_of_natDegree_lt
      ((natDegree_modByMonic_lt _ hΨ hΨ1).trans_eq hm) hred.coeff_natDegree_le
  let L := L₀.codRestrict M hmem
  letI : Module.Finite K M := Module.Finite.span_finset K _
  have hfin : Module.finrank K M < Module.finrank K (Indices → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    have hM : Module.finrank K M ≤ (N + 1) * m := by
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    refine hM.trans_lt ?_
    simp only [Indices, Fintype.card_prod, Fintype.card_fin]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcount
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (K := K) (V := Indices → K) (V₂ := M) (f := L) hfin)
  have hdvd : Ψ ∣ ∑ x, d x • vec x := by
    have h0 := congrArg (fun x : M => (x : K[X][Y])) (LinearMap.mem_ker.mp hd)
    change L₀ d = 0 at h0
    rw [hL₀] at h0
    exact (modByMonic_eq_zero_iff_dvd hΨ).mp h0
  let fr := iterateFrobeniusEquiv K p a
  have hfr (x : K) : (fr.symm x) ^ p ^ a = x := by
    simpa only [fr, iterateFrobeniusEquiv_def] using fr.apply_symm_apply x
  let v (ι : Fin (aW + 1) × Fin m) : K[X][Y] := ∑ β, fr.symm (d (ι, β)) • monoFin β
  refine ⟨v, fun ι => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hd0
    refine ⟨x.1, fun h0 => hx ?_⟩
    have := eq_zero_of_sum_smul_monomialXY_eq_zero' (K := K) injective_val_prod h0 x.2
    rwa [Prod.mk.eta, map_eq_zero_iff _ fr.symm.injective] at this
  · convert hdvd using 1
    rw [show (∑ x, d x • vec x) = ∑ ι, ∑ β, d (ι, β) • vec (ι, β) from Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [v, vec, sum_pow_char_pow, _root_.smul_pow, hfr, Finset.sum_mul, smul_mul_assoc]

/-- **The auxiliary function is nonzero on the curve.** If the `v ι` lie in the span of the
monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), are not all zero, and `m (aV + w (m - 1)) < σ = p ^ b`,
then `Ψ` does not divide `∑ v ι · (Xⁱ Yʲ) ^ σ`, so their resultant is nonzero. This is
Bombieri's independence argument at a simple point of the curve. -/
theorem resultant_ne_zero_auxiliary [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) {b aV aW : ℕ} (hV : m * (aV + w * (m - 1)) < p ^ b)
    (v : Fin (aW + 1) × Fin m → K[X][Y])
    (hv : ∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β))
    (hv0 : ∃ ι, v ι ≠ 0) :
    resultant Ψ (∑ ι, v ι * monoFin ι ^ p ^ b) ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, h0, h1⟩ := exists_simple_point hΨ hirr hder
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_powerSeries_root_of_simple_root hΨ h0 h1
  have hβ' : branchEval a₀ β₀ Ψ = 0 := by rw [branchEval_apply]; exact hβ
  set ι₀ := branchEval a₀ β₀
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have key : ∀ h : K[X][Y], h ≠ 0 → h.degree < m →
      ι₀ h ≠ 0 ∧ (ι₀ h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := by
    intro h hh hlt
    have hres : resultant Ψ h ≠ 0 := by
      refine resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg fun hd => ?_
      have h1 := natDegree_le_of_dvd hd hh
      have h2 := (natDegree_lt_iff_degree_lt hh).mpr hlt
      omega
    have hord := order_branchEval_le hΨ hβ₀ hβ' hres
    refine ⟨fun h0' => ?_, hord⟩
    rw [h0', PowerSeries.order_zero] at hord
    exact absurd hord (by simp)
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  let ι₀L : K[X][Y] →ₗ[K] PowerSeries K :=
    { toFun := ι₀, map_add' := map_add ι₀, map_smul' := branchEval_smul a₀ β₀ }
  set V := Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => (monoFin β : K[X][Y]))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set U := V.map ι₀L
  have hspanV : ∀ h ∈ V, h.degree < m ∧ WeightedDegreeLE w (aV + w * (m - 1)) h :=
    fun h hh => degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w hh
  have hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ b : ℕ) := by
    intro u hu hu0
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    have hh0 : h ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
    obtain ⟨hlt, hw⟩ := hspanV h hh
    have hb : (resultant Ψ h).natDegree ≤ m * (aV + w * (m - 1)) :=
      (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hw).trans_eq (by rw [hm])
    calc (ι₀L h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := (key h hh0 hlt).2
      _ ≤ ((m * (aV + w * (m - 1)) : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ < ((p ^ b : ℕ) : ℕ∞) := by exact_mod_cast hV
  have hy : LinearIndependent K fun ι : Fin (aW + 1) × Fin m => ι₀ (monoFin ι) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hc' : ι₀ (∑ ι, c ι • monoFin ι) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => branchEval_smul a₀ β₀ (c i) (monoFin i)]
      exact hc
    by_cases hz : ∑ ι, c ι • (monoFin ι : K[X][Y]) = 0
    · exact eq_zero_of_sum_smul_monomialXY_eq_zero' injective_val_prod hz i
    · have hlt := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w
        (h := ∑ ι, c ι • monoFin ι) (Submodule.sum_mem _ fun ι _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩))).1
      exact absurd hc' (key _ hz hlt).1
  intro hres0
  have hdvd : Ψ ∣ ∑ ι, v ι * monoFin ι ^ p ^ b := by
    by_contra hnd
    exact resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hnd hres0
  have hzero : ∑ ι, ι₀ (v ι) * ι₀ (monoFin ι) ^ p ^ b = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have := congrArg ι₀ ht
    simpa [map_sum, map_mul, map_pow, hβ'] using this
  obtain ⟨ι, hι⟩ := hv0
  have := PowerSeries.eq_zero_of_sum_mul_pow_eq_zero p b U hU hy
    (u := fun ι => ι₀ (v ι)) (fun ι => Submodule.mem_map_of_mem (hv ι)) hzero ι
  exact (key _ hι (hspanV _ (hv ι)).1).1 this

/-- For a square field size, the auxiliary polynomial vanishes at each rational point. -/
private theorem card_le_of_square_stepanov [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ)
    {a aV aW : ℕ}
    (hV : m * (aV + w * (m - 1)) < p ^ a)
    (hcount : m * (p ^ a * (aV + w * (m - 1)) + (aW + w * (m - 1)) + 1) <
      (m * (aW + 1)) * (m * (aV + 1)))
    (S : Finset (K × K))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + a) = P.1 ∧ P.2 ^ p ^ (a + a) = P.2) :
    S.card ≤ m * (aV + w * (m - 1) + p ^ a * (aW + w * (m - 1))) := by
  classical
  have hm0 : 0 < m := hm ▸ hΨ.natDegree_pos.mpr hirr.ne_one
  obtain ⟨v, hv, hv0, ⟨t, ht⟩⟩ := exists_square_auxiliary p hΨ hm hm0 hΨw hcount
  let g : K[X][Y] := ∑ ι, v ι * monoFin ι ^ p ^ a
  have hres : resultant Ψ g ≠ 0 := resultant_ne_zero_auxiliary p hΨ hirr hder hm hΨw hV v hv hv0
  have hvanish (P : K × K) (hP : P ∈ S) : g.evalEval P.1 P.2 = 0 := by
    obtain ⟨h0, -, hx, hy⟩ := hS P hP
    have hmodel (ι : Fin (aW + 1) × Fin m) :
        (monoFin ι : K[X][Y]).evalEval P.1 P.2 ^ p ^ (a + a) =
          (monoFin ι : K[X][Y]).evalEval P.1 P.2 := by
      simp only [monoFin, monomialXY, evalEval_mul, evalEval_pow, evalEval_C,
        eval_pow, eval_X, evalEval_X, mul_pow, ← pow_mul]
      rw [pow_mul' P.1, pow_mul' P.2, hx, hy]
    have hz := congrArg (fun f : K[X][Y] => f.evalEval P.1 P.2) ht
    simp only [evalEval_finsetSum, evalEval_mul, evalEval_pow, h0, zero_mul] at hz
    have he : (g.evalEval P.1 P.2) ^ p ^ a = 0 := by
      simp only [g, evalEval_finsetSum, sum_pow_char_pow]
      rw [← hz]
      refine Finset.sum_congr rfl fun ι _ => ?_
      simp only [evalEval_mul, evalEval_pow, mul_pow, ← pow_mul, ← pow_add, hmodel]
    exact (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp he
  choose! β hβ using fun P (hP : P ∈ S) =>
    exists_powerSeries_root_of_simple_root hΨ (hS P hP).1 (hS P hP).2.1
  have hord (P : K × K) (hP : P ∈ S) : (1 : ℕ∞) ≤ (branchEval P.1 (β P) g).order := by
    apply PowerSeries.nat_le_order
    intro i hi
    rw [show i = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_branchEval (hβ P hP).1, hvanish P hP]
  have hsum := sum_order_le_natDegree_resultant hΨ S β hβ hres
  simp only [← branchEval_apply] at hsum
  have hlow := Finset.card_nsmul_le_sum S (fun P => (branchEval P.1 (β P) g).order) (1 : ℕ∞) hord
  have hcard : S.card ≤ (resultant Ψ g).natDegree := by
    exact_mod_cast (by simpa [nsmul_eq_mul] using hlow.trans hsum :
      (S.card : ℕ∞) ≤ ((resultant Ψ g).natDegree : ℕ∞))
  refine hcard.trans ((natDegree_resultant_le_of_weightedDegree_le hΨ (hm ▸ hΨw) ?_).trans_eq (by rw [hm]))
  refine WeightedDegreeLE.sum _ fun ι _ => ?_
  have hvw := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w (hv ι)).2
  have hmw : WeightedDegreeLE w (aW + w * (m - 1)) (monoFin ι : K[X][Y]) :=
    WeightedDegreeLE.monomialXY (fin_add_mul_le w ι)
  exact hvw.mul (hmw.pow _)

end Construction

end Polynomial.Bivariate

end CurveSource12

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointUpperBound.lean
section CurveSource13

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **The trivial bound.** Points of `Ψ = 0` whose first coordinate satisfies `a ^ q = a`
(`q ≥ 2`) number at most `q · deg_Y Ψ`. -/
theorem card_le_mul_of_frobenius {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {q : ℕ} (hq : 1 < q)
    (S : Finset (K × K)) (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ P.1 ^ q = P.1) :
    S.card ≤ q * Ψ.natDegree := by
  classical
  have hX : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (card_le_card_mul_of_fibres (X ^ q - X : K[X]).roots.toFinset S
    (fun a => Ψ.map (evalRingHom a)) (D := Ψ.natDegree) (fun P hP => ⟨?_, ?_, ?_⟩)
    (fun a _ => natDegree_map_le)).trans (Nat.mul_le_mul_right _ ?_)
  · refine Multiset.mem_toFinset.mpr ((mem_roots hX).mpr ?_)
    simp [(hS P hP).2]
  · exact (hΨ.map _).ne_zero
  · rw [IsRoot, map_evalRingHom_eval]
    exact (hS P hP).1
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)

/-- One vanishing condition suffices when the two Frobenius exponents agree. -/
private theorem exists_square_stepanov_parameters (m w : ℕ) (hm : 0 < m) :
    ∃ σ₀ C : ℕ, ∀ σ ≥ σ₀, ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      m * (σ * (aV + w * (m - 1)) + (aW + w * (m - 1)) + 1) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤ σ * σ + σ * C := by
  let a := w * (m - 1)
  let c := m * a
  refine ⟨(c + 1) * c + c + m * (a + 1) + 2, 1 + c + c, fun σ hσ => ?_⟩
  let t := (σ - 1) / m
  let u := (σ + c) / m
  have ht₁ : m * t ≤ σ - 1 := Nat.mul_div_le _ _
  have ht₂ : σ - 1 < m * (t + 1) := Nat.lt_mul_div_succ _ hm
  have hu₁ : m * u ≤ σ + c := Nat.mul_div_le _ _
  have hu₂ : σ + c < m * (u + 1) := Nat.lt_mul_div_succ _ hm
  have hat : a ≤ t := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact (show c ≤ σ - 1 by omega))
  have hta : t - a + a = t := Nat.sub_add_cancel hat
  let V := m * (t - a + 1)
  have hV : σ ≤ V + c := by
    have heq : V + c = m * (t + 1) := by simp only [V, c, ← Nat.mul_add]; congr 1; omega
    omega
  have hL : m * (σ * t + (u + a) + 1) ≤ σ * σ + c + m * (a + 1) := by
    have h := Nat.mul_le_mul_left σ (show m * t + 1 ≤ σ by omega)
    rw [mul_add, mul_one] at h
    rw [show m * (σ * t + (u + a) + 1) = σ * (m * t) + m * u + m * (a + 1) by ring]
    omega
  have hR : σ * σ + σ ≤ (σ + c + 1) * V + (c + 1) * c := by
    have h := Nat.mul_le_mul_left (σ + c + 1) hV
    linarith only [h]
  refine ⟨t - a, u, ?_, ?_, ?_⟩
  · rw [show w * (m - 1) = a from rfl, hta]
    omega
  · rw [show w * (m - 1) = a from rfl, hta]
    calc
      _ < (σ + c + 1) * V := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [show w * (m - 1) = a from rfl, hta]
    have h := Nat.mul_le_mul_left σ hu₁
    rw [mul_add] at h
    rw [show m * (t + σ * (u + a)) = m * t + σ * (m * u) + σ * c by simp only [c]; ring,
      show σ * σ + σ * (1 + c + c) = σ * σ + σ * c + σ * c + σ by ring]
    omega

theorem exists_card_le_add_mul_sqrt (m w : ℕ) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ),
      0 < e → Even e → ∀ Ψ : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE w (w * m) Ψ  → ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        P.1 ^ p ^ e = P.1 ∧ P.2 ^ p ^ e = P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun K _ _ p _ _ e he heven Ψ hΨ hirr _ hm _ S hS => ?_⟩
    simpa [eq_one_of_monic_natDegree_zero hΨ hm] using hirr.not_isUnit
  obtain ⟨σ₀, C, hpar⟩ := exists_square_stepanov_parameters m w hm
  refine ⟨max (C : ℝ) (m * σ₀), fun K _ _ p _ _ e he heven Ψ hΨ hirr hder hmΨ hΨw S hS => ?_⟩
  obtain ⟨a, rfl⟩ := heven
  have : PerfectRing K p := PerfectField.toPerfectRing p
  let σ := p ^ a
  have hq : (p : ℝ) ^ (a + a) = (σ : ℝ) ^ 2 := by simp [σ, pow_add, pow_two]
  rw [hq, Real.sqrt_sq (by positivity)]
  by_cases hσ : σ₀ ≤ σ
  · obtain ⟨aV, aW, hV, hcount, hbound⟩ := hpar σ hσ
    have h := (card_le_of_square_stepanov p hΨ hirr hder hmΨ hΨw hV hcount S hS).trans hbound
    have hr : (S.card : ℝ) ≤ (σ : ℝ) ^ 2 + σ * C := by rw [pow_two]; exact_mod_cast h
    calc
      _ ≤ _ := hr
      _ ≤ _ := by rw [mul_comm (σ : ℝ)]; gcongr; exact le_max_left _ _
  · have hq1 : 1 < p ^ (a + a) := one_lt_pow₀ (Fact.out : p.Prime).one_lt he.ne'
    have h := card_le_mul_of_frobenius hΨ hq1 S fun P hP => ⟨(hS P hP).1, (hS P hP).2.2.1⟩
    rw [hmΨ] at h
    have hr : (S.card : ℝ) ≤ (σ : ℝ) ^ 2 * m := by
      rw [← hq]; exact_mod_cast h
    have hσ' : (σ : ℝ) ≤ σ₀ := by exact_mod_cast (le_of_not_ge hσ)
    calc
      _ ≤ _ := hr
      _ ≤ (m * σ₀ : ℝ) * σ := by nlinarith only [mul_le_mul_of_nonneg_left hσ' (show 0 ≤ (σ : ℝ) * m by positivity)]
      _ ≤ _ := by
        have hl := mul_le_mul_of_nonneg_right (le_max_right (C : ℝ) ((m : ℝ) * σ₀)) (Nat.cast_nonneg σ)
        nlinarith only [hl, sq_nonneg (σ : ℝ)]

end Polynomial.Bivariate

end CurveSource13

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointLowerBound.lean
section CurveSource14
/-!
# The lower bound `q - C √q` for an absolutely irreducible plane curve

At each good abscissa, Frobenius permutes the labelled roots by `πa`. If `πa * π = π * τ`,
the value of the linear form for the twist `τ` at the labelling `π` is rational. This value
lies on a unique resolvent factor, which must be fixed by Frobenius. Apply the Stepanov upper
bound to each fixed factor and sum over the twists, weighting by the number of fixed labels.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate Nat

namespace Polynomial.Bivariate

/-- **The bookkeeping.** Let `sᵢ ≤ eᵢ q + U` (`i ∈ I`), with `∑ sᵢ = M · n` and `q - D ≤ n`,
`∑ eᵢ = M`, `∑ fᵢ eᵢ = M` and `0 ≤ fᵢ ≤ μ`. Then `∑ fᵢ sᵢ ≥ M q - μ (#I U + M D)`. -/
theorem le_of_twisted_counts {ι : Type*} (I : Finset ι) (s e f : ι → ℝ) {q U M n D μ : ℝ}
    (hs : ∀ i ∈ I, s i ≤ e i * q + U) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ μ)
    (hsum : ∑ i ∈ I, s i = M * n) (hn : q - D ≤ n) (he : ∑ i ∈ I, e i = M)
    (hfe : ∑ i ∈ I, f i * e i = M) (hU : 0 ≤ U) (_hq : 0 ≤ q) (hM : 0 ≤ M) (hμ : 0 ≤ μ) :
    M * q - μ * (I.card * U + M * D) ≤ ∑ i ∈ I, f i * s i := by
  set t : ι → ℝ := fun i => e i * q + U - s i
  have ht0 : ∀ i ∈ I, 0 ≤ t i := fun i hi => by simp only [t]; linarith [hs i hi]
  have hsumt : ∑ i ∈ I, t i ≤ I.card * U + M * D := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, he,
      Finset.sum_const, nsmul_eq_mul, hsum]
    nlinarith
  have hft : ∑ i ∈ I, f i * t i ≤ μ * ∑ i ∈ I, t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hf i hi).2 (ht0 i hi)
  have hfU : 0 ≤ ∑ i ∈ I, f i * U := Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi).1 hU
  have hfs : ∑ i ∈ I, f i * s i = q * M + ∑ i ∈ I, f i * U - ∑ i ∈ I, f i * t i := by
    simp only [t, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ i ∈ I, f i * (e i * q) = q * ∑ i ∈ I, f i * e i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hfe]
    ring
  rw [hfs]
  nlinarith [mul_le_mul_of_nonneg_left hsumt hμ]

/-- **The counting identities over one fibre.** Suppose every `π ∈ S_m` is attached to exactly
one `Ψ ∈ 𝒪` (through `Z Ψ π`), and let `α ∈ S_m`. Counting, for each `Ψ` and `τ`, the `π` attached
to `Ψ` with `α π = π τ`, the totals are `m!`, and `m!` times the number of fixed points of `α`
when each `τ` is weighted by its number of fixed points. -/
theorem fiber_twisted_count {m : ℕ} {X : Type*} (𝒪 : Finset X)
    (Z : Equiv.Perm (Fin m) → X → Equiv.Perm (Fin m) → Prop) [∀ τ Ψ π, Decidable (Z τ Ψ π)]
    (hZ : ∀ τ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z τ Ψ π) (α : Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun π => Z τ Ψ π ∧ α * π = π * τ).card = m ! ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      (univ.filter fun π => Z τ Ψ π ∧ α * π = π * τ).card =
      m ! * (univ.filter fun i => α i = i).card := by
  classical
  have hconj : ∀ π τ : Equiv.Perm (Fin m), α * π = π * τ ↔ τ = π⁻¹ * α * π := fun π τ => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have hone : ∀ τ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, (if Z τ Ψ π then 1 else 0 : ℕ) = 1 := by
    intro τ π
    obtain ⟨Ψ, ⟨hΨ, hZΨ⟩, huniq⟩ := hZ τ π
    rw [Finset.sum_eq_single Ψ (fun Ψ' hΨ' hne => if_neg fun h => hne (huniq Ψ' ⟨hΨ', h⟩))
      (fun h => absurd hΨ h), if_pos hZΨ]
  have key : ∀ (w : Equiv.Perm (Fin m) → ℕ),
      ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
        (univ.filter fun π => Z τ Ψ π ∧ α * π = π * τ).card =
      ∑ π : Equiv.Perm (Fin m), w (π⁻¹ * α * π) := by
    intro w
    calc ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
          (univ.filter fun π => Z τ Ψ π ∧ α * π = π * τ).card
        = ∑ Ψ ∈ 𝒪, ∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z τ Ψ π ∧ α * π = π * τ then 1 else 0) := by
          refine Finset.sum_congr rfl fun Ψ _ => ?_
          simp only [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z τ Ψ π ∧ α * π = π * τ then 1 else 0) := Finset.sum_comm
      _ = _ := ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single (π⁻¹ * α * π)]
    · simp only [hconj, and_true]
      rw [← Finset.mul_sum, hone, mul_one]
    · intro τ _ hτ
      simp [hconj, hτ]
    · exact fun h => (h (mem_univ _)).elim
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_one] using key fun _ => 1
  · rw [key fun τ => (univ.filter fun i => τ i = i).card]
    simp only [GaloisResolventFactors.card_fixed_conj, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- A monic polynomial of degree `n` over an algebraically closed field is a product of `n`
linear factors, labelled by `Fin n`. -/
theorem exists_eq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {p : K[X]}, p.Monic → p.natDegree = n → ∃ b : Fin n → K, p = ∏ i, (X - C (b i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    exact ⟨Fin.elim0, by rw [eq_one_of_monic_natDegree_zero hp hn]; simp⟩
  | succ n ih =>
    intro p hp hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr hr
    have hmon' : p'.Monic := by
      have := hp; rw [hp'] at this; exact (monic_X_sub_C r).of_mul_monic_left this
    have hdeg' : p'.natDegree = n := by
      have := congrArg natDegree hp'
      rw [(monic_X_sub_C r).natDegree_mul hmon', natDegree_X_sub_C, hn] at this
      omega
    obtain ⟨b, hb⟩ := ih hmon' hdeg'
    exact ⟨Fin.cons r b, by rw [Fin.prod_univ_succ, Fin.cons_zero, hp', hb]; simp⟩

variable {Ω : Type*} [Field Ω]

/-- A nonzero resolvent discriminant gives distinct labelled roots. -/
theorem exists_fibre_labelling [IsAlgClosed Ω] {m : ℕ} {f : Polynomial (Polynomial Ω)} (hf : f.Monic)
    (hm : f.natDegree = m) (c : Fin m → Ω) {a : Ω}
    (hΔ : (resolventDisc f (fun i => C (c i))).eval a ≠ 0) :
    ∃ b : Fin m → Ω, f.map (evalRingHom a) = ∏ i, (X - C (b i)) ∧ Function.Injective b := by
  classical
  obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m (hf.map (evalRingHom a)) (by rw [hf.natDegree_map, hm])
  let u (π : Equiv.Perm (Fin m)) := ∑ i, c i * b (π i)
  have hdisc := (galoisResolvent_spec f (fun i => C (c i)) (evalRingHom a) b hb).2
  change evalRingHom a (resolventDisc f (fun i => C (c i))) ≠ 0 at hΔ
  rw [hdisc] at hΔ
  simp only [coe_evalRingHom, eval_C] at hΔ
  have hu : Function.Injective u := fun π ρ h => by
    by_contra hne
    exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hΔ π (mem_univ _)) ρ
      (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)) (sub_eq_zero.mpr h)
  refine ⟨b, hb, ?_⟩
  intro i j hij
  by_contra hne
  have := @hu 1 (Equiv.swap i j) (by
    simp only [u, Equiv.Perm.one_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Equiv.swap_apply_left, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj])
  exact hne (by simpa using congrArg (· i) this.symm |>.symm)

/-- Frobenius permutes the distinct roots of an invariant fibre. -/
theorem exists_frobenius_perm {m : ℕ} {f : Polynomial (Polynomial Ω)} (fr : Ω ≃+* Ω)
    (hfr : f.map (mapRingHom (fr : Ω →+* Ω)) = f) {α : Ω} (hα : fr α = α) {b : Fin m → Ω}
    (hb : f.map (evalRingHom α) = ∏ i, (X - C (b i))) (hbinj : Function.Injective b)
    : ∃ πa : Equiv.Perm (Fin m), ∀ i, b (πa i) = fr (b i) := by
  classical
  have hP : (f.map (evalRingHom α)).map (fr : Ω →+* Ω) = f.map (evalRingHom α) := by
    conv_rhs => rw [← hfr]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext h <;> simp [hα]
  have hroot : ∀ i, ∃ j, b j = fr (b i) := by
    intro i
    have h0 : (f.map (evalRingHom α)).eval (fr (b i)) = 0 := by
      have h := eval_map_apply (p := f.map (evalRingHom α)) (f := (fr : Ω →+* Ω)) (b i)
      rw [hP] at h
      rw [show fr (b i) = (fr : Ω →+* Ω) (b i) from rfl, h, hb]
      simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [hb, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  choose σ hσ using hroot
  have hinj : Function.Injective σ := fun i j h => hbinj (fr.injective (by rw [← hσ, ← hσ, h]))
  let πa := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  exact ⟨πa, hσ⟩

/-- **The counting identities over all good fibres**, from `fiber_twisted_count`. -/
theorem global_twisted_count {m : ℕ} {A X : Type*} (good : Finset A) (𝒪 : Finset X)
    (Z : A → Equiv.Perm (Fin m) → X → Equiv.Perm (Fin m) → Prop) [∀ a τ Ψ π, Decidable (Z a τ Ψ π)]
    (hZ : ∀ a ∈ good, ∀ τ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a τ Ψ π) (πF : A → Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 τ Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card = m ! * good.card ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 τ Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      m ! * ∑ a ∈ good, (univ.filter fun i => πF a i = i).card := by
  classical
  have hsplit : ∀ Ψ τ, ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
      Z x.1 τ Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      ∑ a ∈ good, (univ.filter fun π => Z a τ Ψ π ∧ πF a * π = π * τ).card := by
    intro Ψ τ
    rw [Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  simp only [hsplit, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm, (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).1, mul_one]
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    exact (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).2

/-- Absorb the bad fibres into the square-root error. -/
theorem sub_mul_sqrt_le_of_twisted_counts {M m q S N I C D s : ℝ} (hM : 0 < M) (hm : 0 ≤ m)
    (hs : 1 ≤ s) (hC : 0 ≤ C) (hD : 0 ≤ D) (hI : I ≤ M * M)
    (key : M * q - m * (I * (C * s) + M * D) ≤ M * S) (hSN : S ≤ N) :
    q - (m * M * C + m * D + m * M) * s ≤ N := by
  have hs0 : 0 ≤ s := by linarith
  have h2 : m * (I * (C * s) + M * D) ≤ m * (M * M * (C * s) + M * D) := by gcongr
  have h3 : M * (q - m * (M * (C * s) + D)) ≤ M * S := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 hM
  have h5 : m * (M * (C * s) + D) ≤ (m * M * C + m * D + m * M) * s := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ m * D by positivity),
      show 0 ≤ m * M * s by positivity]
  linarith

universe u

open GaloisResolventFactors in
/-- **The lower bound `q - c √q` for a monic absolutely irreducible plane curve.** For every
`m` there is `c` such that for every finite field `𝔽_q` and every `g ∈ 𝔽_q[X][Y]` monic of
`Y`-degree and total degree `m`, with `∂g/∂Y ≠ 0` and `g` irreducible over `𝔽̄_q`, the curve
`g = 0` has at least `q - c √q` points in `𝔽_q²`. -/
theorem exists_card_ge_of_monic (m : ℕ) :
    ∃ c : ℝ, ∀ (F : Type) [Field F] [Fintype F] (g : F[X][Y]), g.Monic → g.natDegree = m →
      WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      (∃ s : ℕ, Fintype.card F = s ^ 2) →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun F _ _ g hg hgm _ _ _ hirr => ?_⟩
    exact (hirr.not_isUnit
      (by rw [eq_one_of_monic_natDegree_zero hg hgm, Polynomial.map_one]; exact isUnit_one)).elim
  obtain ⟨D, hD⟩ := exists_natDegree_resolvent_le.{0} m m
  set M := m.factorial
  set T := D + M
  set E := M * D
  choose Cf hCf using fun j => exists_card_le_add_mul_sqrt.{0} j T
  set Cmax : ℝ := ∑ j ∈ range (M + 1), |Cf j|
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨m * M * Cmax + m * E + m * M, fun F _ _ g hg hgm hgw hgd hSquare hirr => ?_⟩
  set q := Fintype.card F
  have hsq0 : (0 : ℝ) ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hncard0 : (0 : ℝ) ≤ ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by positivity
  by_cases hq : q ≤ m * M ^ 2
  · -- small `q`: the left side is `≤ 0`
    have h1 : √(q : ℝ) ≤ m * M := by
      have hqm : q ≤ (m * M) ^ 2 := hq.trans (by
        rw [mul_pow, pow_two m]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right m hm))
      rw [show (m : ℝ) * M = √(((m : ℝ) * M) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hqm)
    have h2 : (q : ℝ) = √(q : ℝ) * √(q : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    have h3 : 0 ≤ (m * M * Cmax + m * E : ℝ) := by positivity
    nlinarith
  push Not at hq
  -- the field `F`, its algebraic closure `Ω` and the Frobenius `fr = (·) ^ q`
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  set alg := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  have : PerfectRing (AlgebraicClosure F) p := PerfectField.toPerfectRing p
  set e : ℕ := (n : ℕ)
  have he : 0 < e := n.pos
  have hqe : q = p ^ e := hcard
  have heven : Even e := by
    obtain ⟨s, hs⟩ := hSquare
    have hpow : p ^ e = s ^ 2 := hqe.symm.trans hs
    have h := congrArg (fun x : ℕ => x.factorization p) hpow
    rw [Nat.factorization_pow_self hp, Nat.factorization_pow] at h
    simp only [Finsupp.smul_apply, smul_eq_mul] at h
    exact ⟨s.factorization p, by omega⟩
  set fr := iterateFrobeniusEquiv (AlgebraicClosure F) p e
  have hfrx : ∀ x, fr x = x ^ p ^ e := fun x => iterateFrobeniusEquiv_def _ p e x
  have hfrφ : ∀ a : F, fr (alg a) = alg a := fun a => by
    rw [hfrx, ← map_pow, ← hqe, FiniteField.pow_card]
  -- the curve over `Ω`
  set f : (AlgebraicClosure F)[X][Y] := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : Function.Injective (mapRingHom alg) := Polynomial.map_injective _ alg.injective
  have hfm : f.natDegree = m := by rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfcoeff : ∀ j, (f.coeff j).natDegree ≤ m := fun j => by
    rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hgm ▸ hgw.coeff_natDegree_le j)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hinjX).mpr hgd
  have hfsep : (f.map (algebraMap (AlgebraicClosure F)[X]
      (FractionRing (AlgebraicClosure F)[X]))).Separable := by
    have hirrK := (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (AlgebraicClosure F)[X])).mp hirr
    refine (Polynomial.separable_iff_derivative_ne_zero hirrK).mpr ?_
    rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr hfd
  have hfr : f.map (mapRingHom (fr : AlgebraicClosure F →+* AlgebraicClosure F)) = f := by
    simp only [f, Polynomial.map_map, mapRingHom_comp]
    congr 2
    exact RingHom.ext hfrφ
  -- the coefficients `cᵢ ∈ F` of the resolvent
  let Ω := AlgebraicClosure F
  let P := Equiv.Perm (Fin m)
  have hq1 : 1 < q := by
    change 1 < Fintype.card F
    rw [← Nat.card_eq_fintype_card]
    exact Finite.one_lt_card
  choose c' hc' hΔ0 using fun τ : P => exists_twisted_resolvent_coefficients f hf hfm hfsep
    fr.toRingHom hq1 (fun x => (hfrx x).trans (congrArg (x ^ ·) hqe.symm)) alg alg.injective
    (univ : Finset F) (by rw [Finset.card_univ]; exact hq) (fun a _ => hfrφ a) τ
  obtain ⟨𝒪, Q, h𝒪, hprod, hmapF, hcnt1, hcnt2⟩ :=
    exists_stable_resolvent_factors f hf hfm hirr hfsep fr hfr c' hc' hΔ0
  have hΦD (τ : P) := (hD _ f (c' τ) hf hfm hfcoeff).1
  have hΔD (τ : P) := (hD _ f (c' τ) hf hfm hfcoeff).2
  let Φ (τ : P) := galoisResolvent f (Polynomial.C ∘ c' τ)
  let Δ := ∏ τ : P, resolventDisc f (Polynomial.C ∘ c' τ)
  have hΔ : Δ ≠ 0 := prod_ne_zero_iff.mpr fun τ _ => hΔ0 τ
  have hΔdeg : Δ.natDegree ≤ E := by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun τ _ => hΔD τ).trans_eq ?_)
    simp [P, E, M, Fintype.card_perm]
  -- the good fibres
  set good : Finset F := univ.filter fun a => Δ.eval (alg a) ≠ 0
  have hgood : (q : ℝ) - E ≤ good.card := by
    have hbad : (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card ≤ E := by
      refine (Finset.card_le_card_of_injOn alg (t := Δ.roots.toFinset) (fun a ha => ?_)
        alg.injective.injOn).trans ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans hΔdeg))
      have ha' := (Finset.mem_filter.mp ha).2
      push Not at ha'
      exact Multiset.mem_toFinset.mpr ((mem_roots hΔ).mpr ha')
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun a => Δ.eval (alg a) ≠ 0)
    rw [Finset.card_univ] at this
    have h' : (q : ℝ) = good.card + (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card := by
      exact_mod_cast this.symm
    have h'' : ((univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card : ℝ) ≤ E := by
      exact_mod_cast hbad
    linarith
  have hfib (a : F) (ha : a ∈ good) : ∃ b : Fin m → Ω, ∃ πa : P,
      f.map (evalRingHom (alg a)) = ∏ i, (X - C (b i)) ∧ Function.Injective b ∧
      ∀ i, b (πa i) = fr (b i) := by
    have hn : (resolventDisc f (Polynomial.C ∘ c' 1)).eval (alg a) ≠ 0 := by
      have hh := (mem_filter.mp ha).2
      simp only [Δ, eval_prod] at hh
      exact prod_ne_zero_iff.mp hh 1 (mem_univ _)
    obtain ⟨b, hb, hbi⟩ := exists_fibre_labelling hf hfm (c' 1) hn
    obtain ⟨πa, hπa⟩ := exists_frobenius_perm fr hfr (hfrφ a) hb hbi
    exact ⟨b, πa, hb, hbi, hπa⟩
  choose! bF πF hbF using hfib
  let u (a : F) (τ π : P) : Ω := ∑ i, c' τ i * bF a (π i)
  let Z (a : F) (τ : P) (Ψ : Polynomial (Polynomial Ω)) (π : P) : Prop := (Q τ Ψ).evalEval (alg a) (u a τ π) = 0
  have hΔa (a : F) (ha : a ∈ good) (τ : P) :
      (resolventDisc f (Polynomial.C ∘ c' τ)).eval (alg a) ≠ 0 := by
    have hh := (mem_filter.mp ha).2
    simp only [Δ, eval_prod] at hh
    exact prod_ne_zero_iff.mp hh τ (mem_univ _)
  have hu (a : F) (ha : a ∈ good) (τ : P) : Function.Injective (u a τ) := by
    intro π ρ h
    by_contra hne
    have hh := hΔa a ha τ
    change evalRingHom (alg a) (resolventDisc f (Polynomial.C ∘ c' τ)) ≠ 0 at hh
    rw [(galoisResolvent_spec f (Polynomial.C ∘ c' τ) (evalRingHom (alg a)) _ (hbF a ha).1).2] at hh
    simp only [Function.comp_apply, coe_evalRingHom, eval_C] at hh
    exact (prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hh π (mem_univ _)) ρ
      (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)) (sub_eq_zero.mpr h)
  have hΦa (a : F) (ha : a ∈ good) (τ : P) :
      (Φ τ).map (evalRingHom (alg a)) = ∏ π : P, (X - C (u a τ π)) := by
    simpa only [Φ, u, Function.comp_apply, coe_evalRingHom, eval_C] using
      (galoisResolvent_spec f (Polynomial.C ∘ c' τ) (evalRingHom (alg a)) _ (hbF a ha).1).1
  have hZ (a : F) (ha : a ∈ good) (τ π : P) : ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a τ Ψ π :=
    (existsUnique_factor_root (Q τ) (hprod τ) (hu a ha τ) (hΦa a ha τ) π).1
  have hdZ (a : F) (ha : a ∈ good) (τ π : P) (Ψ) (hΨ : Ψ ∈ 𝒪) (h : Z a τ Ψ π) :
      (derivative (Q τ Ψ)).evalEval (alg a) (u a τ π) ≠ 0 :=
    (existsUnique_factor_root (Q τ) (hprod τ) (hu a ha τ) (hΦa a ha τ) π).2 Ψ hΨ h
  have huF (a : F) (ha : a ∈ good) (τ π : P) (hπ : πF a * π = π * τ) :
      fr (u a τ π) = u a τ π := by
    simp only [u, map_sum, map_mul]
    refine Fintype.sum_equiv τ _ _ fun i => ?_
    rw [show fr (c' τ i) = c' τ (τ i) from hc' τ i, ← (hbF a ha).2.2]
    exact congrArg (fun β : P => c' τ (τ i) * bF a (β i)) hπ
  have hΦmon (τ : P) : (Φ τ).Monic := galoisResolvent_monic _ _
  have hΦdeg (τ : P) : (Φ τ).natDegree = M := by
    obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m (hf.map (evalRingHom (0 : Ω)))
      (by rw [hf.natDegree_map, hfm])
    have h := (galoisResolvent_spec f (Polynomial.C ∘ c' τ) (evalRingHom 0) b hb).1
    rw [← (hΦmon τ).natDegree_map (evalRingHom 0)]
    show ((Φ τ).map _).natDegree = M
    rw [h, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_perm, Fintype.card_fin, M, P]
  have hΦw (τ : P) : WeightedDegreeLE 1 T (Φ τ) := fun j hj => by
    have hjM : j ≤ M := hΦdeg τ ▸ le_natDegree_of_ne_zero hj
    have hdj : ((Φ τ).coeff j).natDegree ≤ D := hΦD τ j
    simp only [one_mul, T]
    omega
  have h𝒪deg (τ : P) (Ψ) (hΨ : Ψ ∈ 𝒪) : (Q τ Ψ).natDegree ≤ M ∧ WeightedDegreeLE 1 T (Q τ Ψ) := by
    have hdvd : Q τ Ψ ∣ Φ τ := by
      rw [show Φ τ = ∏ a ∈ 𝒪, Q τ a from (hprod τ).symm]
      exact dvd_prod_of_mem _ hΨ
    exact ⟨hΦdeg τ ▸ natDegree_le_of_dvd hdvd (hΦmon τ).ne_zero,
      WeightedDegreeLE.of_dvd (hΦmon τ).ne_zero hdvd (hΦw τ)⟩
  have h𝒪w (τ : P) (Ψ) (hΨ : Ψ ∈ 𝒪) : WeightedDegreeLE T (T * (Q τ Ψ).natDegree) (Q τ Ψ) := by
    intro j hj
    rcases (le_natDegree_of_ne_zero hj).lt_or_eq with hlt | heq
    · have h1 := (h𝒪deg τ Ψ hΨ).2.coeff_natDegree_le j
      have : T * j + T ≤ T * (Q τ Ψ).natDegree := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · subst heq
      rw [(h𝒪 τ Ψ hΨ).1.coeff_natDegree, natDegree_one, zero_add]
  let frX := mapRingHom (fr : Ω →+* Ω)
  let Fset (Ψ : Polynomial (Polynomial Ω)) (τ : P) :=
    (good ×ˢ (univ : Finset P)).filter fun x => Z x.1 τ Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ
  have hq' : (q : ℝ) = (p : ℝ) ^ e := by rw [hqe]; push_cast; ring
  have hbound (Ψ) (hΨ : Ψ ∈ 𝒪) (τ : P) : ((Fset Ψ τ).card : ℝ) ≤
      (if (Q τ Ψ).map frX = Q τ Ψ then 1 else 0) * (q : ℝ) + Cmax * √(q : ℝ) := by
    classical
    have hw (x : F × P) (hx : x ∈ Fset Ψ τ) : x.1 ∈ good :=
      (mem_product.mp (mem_filter.mp hx).1).1
    by_cases hfixed : (Q τ Ψ).map frX = Q τ Ψ
    · let Sset := (Fset Ψ τ).image fun x => (alg x.1, u x.1 τ x.2)
      have hcard : Sset.card = (Fset Ψ τ).card := by
        refine card_image_of_injOn fun x hx y hy hxy => ?_
        have he : x.1 = y.1 := alg.injective (congrArg Prod.fst hxy)
        refine Prod.ext he (hu x.1 (hw x hx) τ ?_)
        simpa only [he] using congrArg Prod.snd hxy
      rw [← hcard, if_pos hfixed, one_mul, hq']
      have hder : derivative (Q τ Ψ) ≠ 0 ∨ Sset = ∅ := by
        by_contra! h
        obtain ⟨z, hz⟩ := h.2
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact hdZ x.1 (hw x hx) τ x.2 Ψ hΨ (mem_filter.mp hx).2.1 (by simp [h.1])
      rcases hder with hder | hempty
      · have h := hCf (Q τ Ψ).natDegree Ω p e he heven (Q τ Ψ)
          (h𝒪 τ Ψ hΨ).1 (h𝒪 τ Ψ hΨ).2 hder rfl (h𝒪w τ Ψ hΨ) Sset (fun z hz => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
            obtain ⟨-, hxZ, hxπ⟩ := mem_filter.mp hx
            refine ⟨hxZ, hdZ x.1 (hw x hx) τ x.2 Ψ hΨ hxZ, ?_, ?_⟩
            · rw [← hfrx, hfrφ]
            · rw [← hfrx, huF x.1 (hw x hx) τ x.2 hxπ])
        have hCle : Cf (Q τ Ψ).natDegree ≤ Cmax :=
          (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cf j|)
            (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (h𝒪deg τ Ψ hΨ).1)))
        nlinarith [Real.sqrt_nonneg ((p : ℝ) ^ e)]
      · rw [hempty, card_empty, Nat.cast_zero]
        positivity
    · have hS0 : Fset Ψ τ = ∅ := eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨Ψ', hΨ', he⟩ := hmapF τ Ψ hΨ
        obtain ⟨-, hxZ, hxπ⟩ := mem_filter.mp hx
        have hz : Z x.1 τ Ψ' x.2 := by
          change (Q τ Ψ').evalEval (alg x.1) (u x.1 τ x.2) = 0
          rw [← he, ← hfrφ x.1, ← huF x.1 (hw x hx) τ x.2 hxπ]
          exact (map_mapRingHom_evalEval fr.toRingHom (Q τ Ψ) (alg x.1) (u x.1 τ x.2)).trans
            ((congrArg fr hxZ).trans (map_zero fr))
        obtain ⟨ζ, _, huniq⟩ := hZ x.1 (hw x hx) τ x.2
        have heq := (huniq Ψ' ⟨hΨ', hz⟩).trans (huniq Ψ ⟨hΨ, hxZ⟩).symm
        exact hfixed (heq ▸ he)
      rw [hS0, card_empty, Nat.cast_zero, if_neg hfixed, zero_mul, zero_add]
      positivity
  -- the fixed points of the Frobenius permutations are the `F`-points of `g`
  have hfix : ∀ a ∈ good, (univ.filter fun i => πF a i = i).card =
      (univ.filter fun y : F => g.evalEval a y = 0).card := by
    intro a ha
    obtain ⟨hb, hbinj, hπ1⟩ := hbF a ha
    have hroot : ∀ x, f.evalEval (alg a) x = ∏ i, (x - bF a i) := fun x => by
      rw [← map_evalRingHom_eval, hb, eval_prod]; simp
    have halg : ∀ y : F, f.evalEval (alg a) (alg y) = alg (g.evalEval a y) := fun y =>
      map_mapRingHom_evalEval alg g a y
    have himg : (univ.filter fun i => πF a i = i).image (bF a) =
        (univ.filter fun y : F => g.evalEval a y = 0).image alg := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hfixi : fr (bF a i) = bF a i := by rw [← hπ1, hi]
        obtain ⟨y, hy⟩ := FiniteField.exists_algebraMap_eq_of_pow_card_eq (F := F)
          (x := bF a i) (by
            have h := hfrx (bF a i)
            rw [hfixi, ← hqe] at h
            exact h.symm)
        refine ⟨y, alg.injective ?_, hy⟩
        rw [map_zero, ← halg, hy, hroot]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      · rintro ⟨y, hy, rfl⟩
        have h0 : ∏ i, (alg y - bF a i) = 0 := by rw [← hroot, halg, hy, map_zero]
        obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
        have hi' : alg y = bF a i := sub_eq_zero.mp hi
        refine ⟨i, hbinj ?_, hi'.symm⟩
        rw [hπ1, ← hi', hfrφ]
    rw [← Finset.card_image_of_injective _ hbinj, himg,
      Finset.card_image_of_injective _ alg.injective]
  -- the `F`-points over the good fibres
  have hpoints : ∑ a ∈ good, (univ.filter fun y : F => g.evalEval a y = 0).card ≤
      {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
    rw [← Finset.card_sigma]
    have := Finset.card_le_card_of_injOn (fun x : Σ _ : F, F => (x.1, x.2))
      (s := good.sigma fun a => univ.filter fun y : F => g.evalEval a y = 0)
      (t := univ.filter fun P : F × F => g.evalEval P.1 P.2 = 0)
      (fun x hx => by
        obtain ⟨-, h⟩ := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun x _ y _ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2))
    refine this.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp
  -- the number of factors
  have h𝒪card : 𝒪.card ≤ M := by
    calc 𝒪.card = ∑ Ψ ∈ 𝒪, 1 := by simp
      _ ≤ ∑ Ψ ∈ 𝒪, (Q 1 Ψ).natDegree := Finset.sum_le_sum fun Ψ hΨ =>
          (h𝒪 1 Ψ hΨ).1.natDegree_pos_of_not_isUnit (h𝒪 1 Ψ hΨ).2.not_isUnit
      _ = (Φ 1).natDegree := by
          rw [show Φ 1 = ∏ a ∈ 𝒪, Q 1 a from (hprod 1).symm,
            natDegree_prod_of_monic _ _ fun Ψ hΨ => (h𝒪 1 Ψ hΨ).1]
      _ = M := hΦdeg 1
  -- the bookkeeping
  obtain ⟨hsum1, hsum2⟩ := global_twisted_count good 𝒪 Z hZ πF
  set I := 𝒪 ×ˢ (univ : Finset (Equiv.Perm (Fin m)))
  set sF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((Fset x.1 x.2).card : ℝ)
  set eF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => if (Q x.2 x.1).map frX = Q x.2 x.1 then 1 else 0
  set fF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((univ.filter fun i => x.2 i = i).card : ℝ)
  have hU : 0 ≤ Cmax * √(q : ℝ) := by positivity
  have hs : ∀ x ∈ I, sF x ≤ eF x * q + Cmax * √(q : ℝ) := fun x hx =>
    hbound x.1 (Finset.mem_product.mp hx).1 x.2
  have hfF : ∀ x ∈ I, 0 ≤ fF x ∧ fF x ≤ m := fun x _ => ⟨by positivity, by
    have := Finset.card_filter_le (univ : Finset (Fin m)) fun i => x.2 i = i
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [fF]
    exact_mod_cast this⟩
  have hsumI : ∑ x ∈ I, sF x = M * good.card := by
    rw [Finset.sum_product]
    simp only [sF]
    exact_mod_cast hsum1
  have heI : ∑ x ∈ I, eF x = M := by
    rw [Finset.sum_product]
    simp only [eF, Finset.sum_boole]
    exact_mod_cast hcnt1
  have hfeI : ∑ x ∈ I, fF x * eF x = M := by
    rw [Finset.sum_product]
    simp only [fF, eF, mul_ite, mul_one, mul_zero]
    simp only [← Finset.sum_filter]
    exact_mod_cast hcnt2
  have hfsI : ∑ x ∈ I, fF x * sF x =
      M * ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) := by
    rw [Finset.sum_product]
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum2
    push_cast at h
    rw [Finset.sum_congr rfl fun a ha => (congrArg (Nat.cast : ℕ → ℝ) (hfix a ha)).symm]
    exact h
  have key := le_of_twisted_counts I sF eF fF hs hfF hsumI hgood heI hfeI hU (by positivity)
    (by positivity) (by positivity)
  rw [hfsI] at key
  have hpts : ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) ≤
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by exact_mod_cast hpoints
  have hIcard : (I.card : ℝ) ≤ M * M := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right _ h𝒪card
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsq1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  exact sub_mul_sqrt_le_of_twisted_counts hMpos (by positivity) hsq1 hCmax0 (by positivity) hIcard key hpts

end Polynomial.Bivariate

end CurveSource14

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovBound.lean
section CurveSource15
/-!
# The Weil lower bound for absolutely irreducible plane curves

Let `F` be a finite field with `q` elements and let `f ∈ F[x, y]` be irreducible over an algebraic
closure of `F`, of total degree at most `d`. Then `f` has at least `q - c √q` zeros in `F²`, where
`c` depends only on `d`.

## Main results

* `MvPolynomial.exists_card_zeroSet_ge_of_absolutelyIrreducible`: the Weil lower bound for
  absolutely irreducible plane curves.
-/

open Polynomial
open scoped Polynomial.Bivariate

universe u

namespace MvPolynomial

open Polynomial.Bivariate

/-- **The Weil lower bound for absolutely irreducible plane curves over square finite fields.** There is `c`, depending
only on `d`, such that over every finite field `F` with `q` elements every `f ∈ F[x, y]` of total
degree at most `d` which is irreducible over an algebraic closure of `F` has at least `q - c √q`
zeros in `F²`. -/
theorem exists_card_zeroSet_ge_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, ∀ (F : Type) [Field F] [Fintype F] (f : MvPolynomial (Fin 2) F),
      f.totalDegree ≤ d → (∃ s : ℕ, Fintype.card F = s ^ 2) →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) := by
  choose cm hcm using fun m => Polynomial.Bivariate.exists_card_ge_of_monic m
  set S : ℝ := ∑ m ∈ Finset.range (d + 1), |cm m|
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => abs_nonneg (cm m)
  refine ⟨S + √(d + 2), fun F _ _ f hfd hSquare hirr => ?_⟩
  have hsq := Real.sqrt_nonneg (Fintype.card F : ℝ)
  have hss : √(Fintype.card F : ℝ) * √(Fintype.card F) = Fintype.card F :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rcases le_or_gt (Fintype.card F) (d + 1) with hq | hq
  · have hle : √(Fintype.card F : ℝ) ≤ √(d + 2) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : Fintype.card F ≤ d + 2))
    have : (Fintype.card F : ℝ) ≤ (S + √(d + 2)) * √(Fintype.card F) := by
      nlinarith [mul_le_mul_of_nonneg_right hle hsq]
    exact (sub_nonpos.mpr this).trans (Nat.cast_nonneg _)
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hSquare hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S + √(d + 2) :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun m _ => abs_nonneg (cm m))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hfd))).trans
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_right hcS hsq]

end MvPolynomial

end CurveSource15

end

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- A geometric irreducible factor through a specified zero. -/
private theorem exists_factor_vanishing {K ι : Type} [Field K] [Finite ι]
    (a : ι → K) (P : MvPolynomial ι K) (hP : P ≠ 0) (ha : eval a P = 0) :
    ∃ g : MvPolynomial ι K, Irreducible g ∧ g ∣ P ∧ eval a g = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu => exact ((hu.map (eval a)).ne_zero ha).elim
  | mul b g _ hg ih =>
    rw [map_mul, mul_eq_zero] at ha
    rcases ha with ha | ha
    · exact ⟨g, hg, dvd_mul_right _ _, ha⟩
    · obtain ⟨r, hr, hdiv, hzero⟩ := ih (right_ne_zero_of_mul hP) ha
      exact ⟨r, hr, hdiv.trans (dvd_mul_left _ _), hzero⟩

/-- At a zero where a partial derivative is nonzero, the unique geometric
factor through the zero can be normalized to have fixed coefficients. -/
theorem exists_fixed_factor_at_simple_zero {K ι : Type} [Field K] [Finite ι]
    (F : K ≃+* K) (P : MvPolynomial ι K) (a : ι → K) (i : ι)
    (hP : map F.toRingHom P = P) (ha : F ∘ a = a)
    (hz : eval a P = 0) (hs : eval a (pderiv i P) ≠ 0) :
    ∃ g : MvPolynomial ι K, Irreducible g ∧ g ∣ P ∧ map F.toRingHom g = g ∧ eval a g = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨g, hg, ⟨q, hq⟩, hga⟩ := exists_factor_vanishing a P hP0 hz
  have hqa : eval a q ≠ 0 := by
    intro h
    apply hs
    rw [hq, pderiv_mul, map_add, map_mul, map_mul, h, hga, mul_zero, zero_mul, add_zero]
  let g' := map F.toRingHom g
  have hg' : Irreducible g' :=
    (MulEquiv.irreducible_iff (mapEquiv ι F).toMulEquiv).mpr hg
  have hg'a : eval a g' = 0 := by
    change eval a (map F.toRingHom g) = 0
    rw [eval_map, ← ha]
    exact (eval₂_comp F.toRingHom a g).symm.trans (by rw [hga, map_zero])
  have hdiv : g' ∣ P := by
    rw [← hP, hq, map_mul]
    exact dvd_mul_right _ _
  have hdivg : g' ∣ g := by
    rw [hq] at hdiv
    rcases hg'.prime.dvd_or_dvd hdiv with h | ⟨r, hr⟩
    · exact h
    · exact (hqa (by rw [hr, map_mul, hg'a, zero_mul])).elim
  obtain ⟨u, hu⟩ := hg'.associated_of_dvd hg hdivg
  obtain ⟨c, hc, huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  change g' * (u : MvPolynomial ι K) = g at hu
  rw [huc] at hu
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hg.ne_zero
  let b := g.coeff m
  have hb : b ≠ 0 := hm
  let f := C b⁻¹ * g
  have hf : Associated f g := by
    refine associated_of_dvd_dvd ?_ (dvd_mul_left _ _)
    exact ⟨C b, by dsimp [f]; rw [mul_comm _ (C b), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]⟩
  have hscalar : F b * c = b := by
    have he := congrArg (coeff m) hu
    rw [mul_comm, coeff_C_mul, coeff_map] at he
    exact (mul_comm _ _).trans he
  refine ⟨f, hf.irreducible_iff.mpr hg, hf.dvd.trans ⟨q, hq⟩, ?_, by simp [f, hga]⟩
  ext k
  rw [coeff_map]
  change F ((C b⁻¹ * g).coeff k) = (C b⁻¹ * g).coeff k
  have he := congrArg (coeff k) hu
  rw [mul_comm, coeff_C_mul, coeff_map] at he
  have hratio : (F b)⁻¹ = b⁻¹ * c := by
    field_simp [hb, (map_ne_zero F).mpr hb]
    simpa [mul_comm] using hscalar.symm
  rw [coeff_C_mul, map_mul, map_inv₀, hratio, mul_assoc]
  exact congrArg (b⁻¹ * ·) he

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

private theorem exists_polynomial_over_fixedField {ι K : Type} [Field K] (F : K →+* K)
    (H : MvPolynomial ι K) (hH : map F H = H) :
    ∃ P : MvPolynomial ι (F.eqLocusField (RingHom.id K)),
      map (F.eqLocusField (RingHom.id K)).subtype P = H := by
  classical
  let E := F.eqLocusField (RingHom.id K)
  have hcoeff (e : ι →₀ ℕ) : F (H.coeff e) = H.coeff e := by
    rw [← coeff_map, hH]
  let P := ∑ e ∈ H.support, monomial e (⟨H.coeff e, hcoeff e⟩ : E)
  refine ⟨P, ?_⟩
  simp only [P, map_sum, map_monomial]
  exact support_sum_monomial_coeff H

/-- The boundary of a plane section meets the component through the smooth
point in at most a bounded number of points. -/
private theorem plane_boundary_count {K L : Type} [Field K] [Field L] [Finite L]
    (e : L →+* K) (f g : MvPolynomial (Fin 2) K) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfd : f.totalDegree ≤ D) (hgd : g.totalDegree ≤ D) :
    Nat.card {z : Fin 2 → L // eval (e ∘ z) f = 0 ∧ eval (e ∘ z) g = 0} ≤ 2 * D ^ 3 := by
  classical
  let Z := {z : Fin 2 → L // eval (e ∘ z) f = 0 ∧ eval (e ∘ z) g = 0}
  let : Fintype Z := Fintype.ofFinite _
  let v (z : Z) := (e (z.1 0), e (z.1 1))
  have hv : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    funext i
    fin_cases i
    · exact e.injective (congrArg Prod.fst h)
    · exact e.injective (congrArg Prod.snd h)
  let B := Polynomial.Bivariate.equivMvPolynomial K
  have hdeg (F : MvPolynomial (Fin 2) K) (hF : F.totalDegree ≤ D) :
      ∀ i, ((B.symm F).coeff i).natDegree ≤ D := by
    intro i
    by_cases h : (B.symm F).coeff i = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((Polynomial.Bivariate.natDegree_coeff_add_le_totalDegree (B.symm F) i h).trans
          (by rwa [B.apply_symm_apply]))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hv]
  refine Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd
    (f := B.symm f) (g := B.symm g) ((MulEquiv.irreducible_iff B.symm.toMulEquiv).mpr hf)
    (fun h => hfg (by simpa only [B.apply_symm_apply] using map_dvd B h))
    (hdeg f hfd) (hdeg g hgd) ?_ ?_ _ ?_
  · exact (Polynomial.Bivariate.natDegree_le_totalDegree _).trans (by rwa [B.apply_symm_apply])
  · exact (Polynomial.Bivariate.natDegree_le_totalDegree _).trans (by rwa [B.apply_symm_apply])
  · intro P hP
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hP
    have he (F : MvPolynomial (Fin 2) K) : eval (e ∘ z.1) F =
        (B.symm F).evalEval (v z).1 (v z).2 := by
      have h := Polynomial.Bivariate.eval_equivMvPolynomial (B.symm F) (e ∘ z.1)
      change eval (e ∘ z.1) (B (B.symm F)) = _ at h
      rwa [B.apply_symm_apply] at h
    rw [← he f, ← he g]
    exact z.2

/-- Every plane section with a smooth fixed point contains a rational component.
The uniform plane-curve estimate applies to that component alone. -/
private theorem exists_plane_count_threshold (D : ℕ) :
    ∃ B : ℕ, ∀ {K : Type} [Field K] (F : K ≃+* K)
      [Fintype (F.toRingHom.eqLocusField (RingHom.id K))]
      [IsAlgClosure (F.toRingHom.eqLocusField (RingHom.id K)) K],
      B ≤ Nat.card (F.toRingHom.eqLocusField (RingHom.id K)) →
      (∃ s : ℕ, Nat.card (F.toRingHom.eqLocusField (RingHom.id K)) = s ^ 2) →
      ∀ (P R : MvPolynomial (Fin 2) K) (a : Fin 2 → K), P.totalDegree ≤ D → R.totalDegree ≤ D →
        map F.toRingHom P = P → F ∘ a = a → eval a P = 0 → eval a R ≠ 0 → eval a (pderiv 0 P) ≠ 0 →
        let L := F.toRingHom.eqLocusField (RingHom.id K)
        Nat.card L ≤ 2 * Nat.card {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) R ≠ 0} := by
  classical
  obtain ⟨c, hc⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible D
  obtain ⟨B, hB⟩ := exists_nat_gt ((4 * |c|) ^ 2)
  refine ⟨max B (8 * D ^ 3), fun {K} _ F _ _ hq hSquare P R a hD hRD hP hF ha hRa hs => ?_⟩
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  obtain ⟨g, hg, hdiv, hfix, hga⟩ := exists_fixed_factor_at_simple_zero F P a 0 hP hF ha hs
  obtain ⟨g₀, hg₀⟩ := exists_polynomial_over_fixedField F.toRingHom g hfix
  have hP0 : P ≠ 0 := by rintro rfl; simp at hs
  have hD₀ : g₀.totalDegree ≤ D := by
    have hdeg : (map L.subtype g₀).totalDegree = g₀.totalDegree := by
      simp only [totalDegree, support_map_of_injective _ L.subtype.injective]
    exact hdeg ▸ hg₀ ▸ (totalDegree_le_of_dvd_of_isDomain hdiv hP0).trans hD
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) K
  have habs : Irreducible (map (algebraMap L (AlgebraicClosure L)) g₀) := by
    apply (MulEquiv.irreducible_iff (mapEquiv (Fin 2) e.toRingEquiv).toMulEquiv).mp
    change Irreducible (map e.toRingHom (map (algebraMap L (AlgebraicClosure L)) g₀))
    rw [map_map, show e.toRingHom.comp (algebraMap L (AlgebraicClosure L)) = L.subtype from
      RingHom.ext e.commutes, hg₀]
    exact hg
  let S := {z : Fin 2 → L | eval z g₀ = 0}
  let Good := {z : S // eval (L.subtype ∘ z.1) R ≠ 0}
  let Bad := {z : S // ¬ eval (L.subtype ∘ z.1) R ≠ 0}
  let T := {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) R ≠ 0}
  have hgS (z : S) : eval (L.subtype ∘ z.1) g = 0 := by
    have he := (eval₂_comp L.subtype z.1 g₀).symm
    rw [← eval_map, hg₀, show eval z.1 g₀ = 0 from z.2, map_zero] at he
    exact he
  let incl : Good → T := fun z => ⟨z.1.1, (by
    obtain ⟨w, rfl⟩ := hdiv
    rw [map_mul, hgS z.1, zero_mul]), z.2⟩
  have hGood : Nat.card Good ≤ Nat.card T := Nat.card_le_card_of_injective incl fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : T => w.1) h))
  have hgR : ¬ g ∣ R := by
    rintro ⟨u, rfl⟩
    exact hRa (by rw [map_mul, hga, zero_mul])
  have hBad : Nat.card Bad ≤ 2 * D ^ 3 := by
    let U := {z : Fin 2 → L // eval (L.subtype ∘ z) g = 0 ∧ eval (L.subtype ∘ z) R = 0}
    let f (z : Bad) : U := ⟨z.1.1, hgS z.1, not_ne_iff.mp z.2⟩
    exact (Nat.card_le_card_of_injective f fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun w : U => w.1) h))).trans
      (plane_boundary_count L.subtype g R hg hgR D ((totalDegree_le_of_dvd_of_isDomain hdiv hP0).trans hD) hRD)
  have hsum : Nat.card S = Nat.card Good + Nat.card Bad := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun z : S => eval (L.subtype ∘ z.1) R ≠ 0))).symm
  have hSquare' : ∃ s : ℕ, Fintype.card L = s ^ 2 := by
    rwa [← Nat.card_eq_fintype_card]
  have hlower := hc L g₀ hD₀ hSquare' habs
  rw [← Nat.card_eq_fintype_card] at hlower
  let q := Nat.card L
  have hq' : (4 * |c|) ^ 2 ≤ (q : ℝ) := hB.le.trans (by exact_mod_cast (le_max_left _ _).trans hq)
  have h4c : 4 * |c| ≤ √(q : ℝ) := by
    nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q : 0 ≤ (q : ℝ)), abs_nonneg c]
  have herr : 4 * c * √(q : ℝ) ≤ q := by
    calc
      _ ≤ √(q : ℝ) * √(q : ℝ) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_abs_self c) (by norm_num)).trans h4c) (Real.sqrt_nonneg _)
      _ = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hS : 3 * q ≤ 4 * Nat.card S := by
    have h : 3 * (q : ℝ) ≤ 4 * Nat.card S := by change (q : ℝ) - c * √(q : ℝ) ≤ Nat.card S at hlower; linarith
    exact_mod_cast h
  have hq'' : 8 * D ^ 3 ≤ q := (le_max_right _ _).trans hq
  change q ≤ 2 * Nat.card T
  omega

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- The `u`-th line through the projection of `a`, retaining the transverse coordinate. -/
private def radialCoordinates {R : Type} [CommRing R] {n : ℕ}
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    Option (Fin (n + 1)) → R :=
  Option.elim' (z 0) (Fin.cons (a (some 0) + z 1)
    (fun i => a (some i.succ) + u i * z 1))

private theorem map_radialCoordinates {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (f : R →+* S) (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    f ∘ radialCoordinates a u z = radialCoordinates (f ∘ a) (f ∘ u) (f ∘ z) := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i using Fin.cases <;> simp [radialCoordinates]

private noncomputable def radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) : MvPolynomial (Fin 2) R :=
  aeval (radialCoordinates (C ∘ a) (C ∘ u) X) f

private theorem eval_radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    eval z (radialSlice f a u) = eval (radialCoordinates a u z) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R := aeval z
  change e (aeval (radialCoordinates (C ∘ a) (C ∘ u) X) f) = _
  rw [comp_aeval_apply]
  change aeval (e.toRingHom ∘ radialCoordinates (C ∘ a) (C ∘ u) X) f = _
  rw [map_radialCoordinates]
  have hc : e.toRingHom.comp C = RingHom.id R := by ext c; simp [e]
  have hx : e.toRingHom ∘ X = z := funext fun i => aeval_X z i
  rw [hx, ← Function.comp_assoc, ← Function.comp_assoc]
  change aeval (radialCoordinates (⇑(e.toRingHom.comp C) ∘ a)
    (⇑(e.toRingHom.comp C) ∘ u) z) f = _
  rw [hc]
  rfl

private theorem map_radialSlice {K L : Type} [Field K] [Field L] {n : ℕ}
    (φ : K →+* L) (f : MvPolynomial (Option (Fin (n + 1))) K)
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) :
    map φ (radialSlice f a u) = radialSlice (map φ f) (φ ∘ a) (φ ∘ u) := by
  simp only [radialSlice, aeval_eq_bind₁, map_bind₁]
  change bind₁ ((map φ) ∘ radialCoordinates (C ∘ a) (C ∘ u) X) (map φ f) = _
  rw [map_radialCoordinates]
  have hc : (map φ : MvPolynomial (Fin 2) K →+* _).comp C = C.comp φ := by ext c; simp
  have hx : (map φ : MvPolynomial (Fin 2) K →+* _) ∘ X = X := funext fun i => map_X _ _
  rw [hx, ← Function.comp_assoc, ← Function.comp_assoc]
  change bind₁ (radialCoordinates (⇑((map φ).comp C) ∘ a) (⇑((map φ).comp C) ∘ u) X) _ = _
  rw [hc]
  rfl

private theorem pderiv_radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) :
    pderiv 0 (radialSlice f a u) = radialSlice (pderiv none f) a u := by
  classical
  let v := radialCoordinates (C ∘ a) (C ∘ u) (X : Fin 2 → MvPolynomial (Fin 2) R)
  have hv (i : Option (Fin (n + 1))) : (pderiv 0) (v i) =
      aeval v (pderiv none (X i : MvPolynomial (Option (Fin (n + 1))) R)) := by
    rcases i with _ | i
    · simp [v, radialCoordinates]
    · cases i using Fin.cases <;> simp [v, radialCoordinates, pderiv_X]
  change pderiv 0 (aeval v f) = aeval v (pderiv none f)
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add g h hg hh => simp only [map_add, hg, hh]
  | mul_X g i hg => simp only [map_mul, pderiv_mul, aeval_X, hg, hv, map_add]

private theorem totalDegree_aeval_le_of_linear {R ι κ : Type} [CommRing R]
    (v : ι → MvPolynomial κ R) (hv : ∀ i, (v i).totalDegree ≤ 1) (f : MvPolynomial ι R) :
    (aeval v f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff f, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow (v i) (e i)).trans (by simpa using Nat.mul_le_mul_left (e i) (hv i))).trans
      (le_totalDegree he)

private theorem totalDegree_radialSlice_le {K : Type} [Field K] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) K)
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) :
    (radialSlice f a u).totalDegree ≤ f.totalDegree := by
  apply totalDegree_aeval_le_of_linear
  rintro (_ | i)
  · simp [radialCoordinates]
  · cases i using Fin.cases with
    | zero => exact (totalDegree_add _ _).trans (by simp)
    | succ i =>
      apply (totalDegree_add _ _).trans
      simp only [Function.comp_apply, totalDegree_C, zero_le, max_eq_right]
      exact (totalDegree_mul _ _).trans (by simp)

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

private theorem exists_hypersurface_smooth_zero {K ι : Type} [Field K] [IsAlgClosed K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] {H R : MvPolynomial ι K} (hH : Irreducible H) (hR : R ∉ Ideal.span {H}) :
    ∃ (i : ι) (a : ι → K), eval a H = 0 ∧ eval a (pderiv i H) ≠ 0 ∧ eval a R ≠ 0 := by
  classical
  have hex : ∃ i, pderiv i H ≠ 0 := by
    by_contra! h
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p h
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one (hg ▸ hH)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < H.totalDegree := by
    by_contra! h
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [he, pderiv_C] at hi
    exact hi rfl
  have hdeg : (pderiv i H).totalDegree < H.totalDegree := by
    apply (Finset.sup_lt_iff hpos).2
    intro m hm
    have hm' : m + Finsupp.single i 1 ∈ H.support := by
      have hc := mem_support_iff.mp hm
      rw [coeff_pderiv] at hc
      exact mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have he := le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at he
    omega
  let I : Ideal (MvPolynomial ι K) := Ideal.span {H}
  let : I.IsPrime := (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime
  have hmem : pderiv i H * R ∉ vanishingIdeal K (zeroLocus K I) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    intro hm
    exact ((inferInstance : I.IsPrime).mem_or_mem hm).elim
      (fun h => hdeg.not_ge (totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) hi)) hR
  rw [mem_vanishingIdeal_iff] at hmem
  push Not at hmem
  obtain ⟨a, ha, hda⟩ := hmem
  rw [map_mul, mul_ne_zero_iff] at hda
  exact ⟨i, a, ha H (Ideal.subset_span (Set.mem_singleton H)), hda⟩

private theorem radialCoordinates_zero_last {K : Type} [Field K] {n : ℕ}
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) (z : Fin 2 → K) (hz : z 1 = 0) :
    radialCoordinates a u z = Option.elim' (z 0) (a ∘ some) := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i using Fin.cases <;> simp [radialCoordinates, hz]

private theorem finite_radial_axis_zeros {K : Type} [Field K] {n : ℕ}
    (H : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (ha : eval a (pderiv none H) ≠ 0) :
    Finite {y : K // eval (Option.elim' y (a ∘ some)) H = 0} := by
  let v := Option.elim' (Polynomial.X : Polynomial K) (Polynomial.C ∘ a ∘ some)
  have he (y : K) (f : MvPolynomial (Option (Fin (n + 1))) K) :
      (aeval v f).eval y = eval (Option.elim' y (a ∘ some)) f := by
    change Polynomial.aeval y (aeval v f) = _
    rw [comp_aeval_apply]
    change aeval (fun i => Polynomial.aeval y (v i)) f = aeval _ f
    apply congrArg (fun w => aeval w f)
    funext i
    cases i <;> simp [v]
  have hd (f : MvPolynomial (Option (Fin (n + 1))) K) :
      Polynomial.derivative (aeval v f) = aeval v (pderiv none f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.derivative_mul, hf, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      cases i <;> simp [v, pderiv_X, mul_comm, add_comm]
  have hA : Option.elim' (a none) (a ∘ some) = a := funext fun i => by cases i <;> rfl
  have hn : aeval v H ≠ 0 := by
    intro h
    have h' := he (a none) (pderiv none H)
    rw [hA, ← hd, h, map_zero, Polynomial.eval_zero] at h'
    exact ha h'.symm
  have hs : {y : K | (aeval v H).IsRoot y} = {y : K | eval (Option.elim' y (a ∘ some)) H = 0} := by
    ext y
    exact congrArg (· = 0) (he y H) |>.to_iff
  change Finite (↥{y : K | eval (Option.elim' y (a ∘ some)) H = 0})
  rw [← hs]
  exact (Polynomial.finite_setOfPred_isRoot hn).to_subtype

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

/-- Each line through the smooth point yields a plane section with a component
through that point defined over the fixed field. Away from the common axis,
the direction and the two plane coordinates are recovered from the point. -/
private theorem radial_count {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) [Fintype (F.toRingHom.eqLocusField (RingHom.id K))]
    (H R : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (hH : map F.toRingHom H = H) (hF : F ∘ a = a)
    (ha : eval a H = 0) (hd : eval a (pderiv none H) ≠ 0) (hRa : eval a R ≠ 0)
    (lower : ∀ P S : MvPolynomial (Fin 2) K, ∀ w : Fin 2 → K,
      P.totalDegree ≤ max H.totalDegree R.totalDegree → S.totalDegree ≤ max H.totalDegree R.totalDegree →
      map F.toRingHom P = P → F ∘ w = w → eval w P = 0 → eval w S ≠ 0 → eval w (pderiv 0 P) ≠ 0 →
      let L := F.toRingHom.eqLocusField (RingHom.id K)
      Nat.card L ≤ 2 * Nat.card {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) S ≠ 0})
    (hq : 4 * Nat.card {y : K // eval (Option.elim' y (a ∘ some)) H = 0} ≤
      Nat.card (F.toRingHom.eqLocusField (RingHom.id K))) :
    let L := F.toRingHom.eqLocusField (RingHom.id K)
    Nat.card L ^ (n + 1) ≤ 4 * Nat.card {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} := by
  classical
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  let T := {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0}
  let W := {y : K // eval (Option.elim' y (a ∘ some)) H = 0}
  let : Finite W := finite_radial_axis_zeros H a hd
  let V := Fin n → L
  let a₀ : Option (Fin (n + 1)) → L := fun i => ⟨a i, congrFun hF i⟩
  let P (u : V) := radialSlice H a (L.subtype ∘ u)
  let R' (u : V) := radialSlice R a (L.subtype ∘ u)
  let S (u : V) := {z : Fin 2 → L // eval (L.subtype ∘ z) (P u) = 0 ∧ eval (L.subtype ∘ z) (R' u) ≠ 0}
  let good (u : V) := {z : S u // z.1 1 ≠ 0}
  have hGood (u : V) : Nat.card L ≤ 4 * Nat.card (good u) := by
    let w : Fin 2 → K := ![a none, 0]
    have hw : F ∘ w = w := by
      funext i
      fin_cases i
      · exact congrFun hF none
      · exact map_zero F
    have hFu : F ∘ (L.subtype ∘ u) = L.subtype ∘ u := funext fun i => (u i).2
    have hP : map F.toRingHom (P u) = P u := by
      change map F.toRingHom (radialSlice H a (L.subtype ∘ u)) = _
      rw [map_radialSlice, hH]
      change radialSlice H (F ∘ a) (F ∘ (L.subtype ∘ u)) = _
      rw [hF, hFu]
    have hw' : radialCoordinates a (L.subtype ∘ u) w = a := by
      rw [radialCoordinates_zero_last _ _ _ rfl]
      funext i
      cases i <;> rfl
    have hwS : eval w (P u) = 0 := by
      rw [show P u = radialSlice H a (L.subtype ∘ u) from rfl, eval_radialSlice, hw', ha]
    have hdS : eval w (pderiv 0 (P u)) ≠ 0 := by
      rw [show P u = radialSlice H a (L.subtype ∘ u) from rfl, pderiv_radialSlice, eval_radialSlice, hw']
      exact hd
    have hwR : eval w (R' u) ≠ 0 := by
      rw [show R' u = radialSlice R a (L.subtype ∘ u) from rfl, eval_radialSlice, hw']
      exact hRa
    have hlow : Nat.card L ≤ 2 * Nat.card (S u) := lower (P u) (R' u) w
      ((totalDegree_radialSlice_le H a _).trans (le_max_left _ _))
      ((totalDegree_radialSlice_le R a _).trans (le_max_right _ _)) hP hw hwS hwR hdS
    let bad := {z : S u // ¬ z.1 1 ≠ 0}
    let incl : bad → W := fun z => ⟨z.1.1 0, by
      have hz := z.1.2.1
      have h0 : (L.subtype ∘ z.1.1) 1 = 0 := by
        change L.subtype (z.1.1 1) = 0
        rw [not_ne_iff.mp z.2, map_zero]
      change eval (L.subtype ∘ z.1.1) (radialSlice H a (L.subtype ∘ u)) = 0 at hz
      rw [eval_radialSlice, radialCoordinates_zero_last _ _ _ h0] at hz
      exact hz⟩
    have hbad : Nat.card bad ≤ Nat.card W := Nat.card_le_card_of_injective incl (by
      intro z z' h
      apply Subtype.ext
      apply Subtype.ext
      funext i
      fin_cases i
      · exact L.subtype.injective (congrArg (fun y : W => y.1) h)
      · exact (not_ne_iff.mp z.2).trans (not_ne_iff.mp z'.2).symm)
    have hsplit : Nat.card (good u) + Nat.card bad = Nat.card (S u) := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun z : S u => z.1 1 ≠ 0))
    change 4 * Nat.card W ≤ Nat.card L at hq
    omega
  let incl : (Σ u : V, good u) → T := fun z =>
    ⟨radialCoordinates a₀ z.1 z.2.1.1, by
      rw [map_radialCoordinates L.subtype]
      rw [← eval_radialSlice, ← eval_radialSlice]
      exact z.2.1.2⟩
  have hinj : Function.Injective incl := by
    rintro ⟨u, z⟩ ⟨u', z'⟩ h
    have he := congrArg (fun x : T => x.1) h
    have h0 : z.1.1 0 = z'.1.1 0 := congrFun he none
    have h1 : z.1.1 1 = z'.1.1 1 := add_left_cancel (congrFun he (some 0))
    have hu : u = u' := by
      funext i
      have hi : a₀ (some i.succ) + u i * z.1.1 1 = a₀ (some i.succ) + u' i * z'.1.1 1 :=
        congrFun he (some i.succ)
      rw [← h1] at hi
      exact mul_right_cancel₀ z.2 (add_left_cancel hi)
    subst u'
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
  change Nat.card L ^ (n + 1) ≤ 4 * Nat.card T
  calc
    _ = ∑ _u : V, Nat.card L := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, pow_succ]
      rfl
    _ ≤ ∑ u : V, 4 * Nat.card (good u) := Finset.sum_le_sum (fun u _ => hGood u)
    _ = 4 * Nat.card (Σ u : V, good u) := by rw [Nat.card_sigma, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hinj)

end OMA.KacQuasifree.H1

namespace OMA.KacQuasifree.H1

open MvPolynomial

private theorem fixedField_isAlgClosure {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (j : ℕ) : IsAlgClosure ((iterateFrobenius K p j).eqLocusField (RingHom.id K)) K := by
  let E := (iterateFrobenius K p j).eqLocusField (RingHom.id K)
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨m, hm, hmx⟩ := Function.mem_periodicPts.mp (mem_periodicPts_frobenius_of_algebraic p x)
  change (frobenius K p)^[m] x = x at hmx
  rw [← coe_iterateFrobenius, iterateFrobenius_def] at hmx
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero E hm.ne' (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hmx]

private theorem radial_growth {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    {n : ℕ} (H R : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (ha : eval a H = 0) (hd : eval a (pderiv none H) ≠ 0) (hRa : eval a R ≠ 0) :
    ∃ r B : ℕ, 0 < r ∧ ∀ j : ℕ, B ≤ j → 0 < j → r ∣ j →
      (p ^ j) ^ (n + 1) ≤ 4 * Nat.card {z : Option (Fin (n + 1)) → K //
        (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z} := by
  classical
  obtain ⟨M, hM⟩ := exists_plane_count_threshold (max H.totalDegree R.totalDegree)
  let W := {y : K // eval (Option.elim' y (a ∘ some)) H = 0}
  obtain ⟨r, hr, hH⟩ := exists_iterateFrobenius_fixes_polynomial_finset p {H}
  obtain ⟨s, hs, hsFix⟩ := exists_pos_common_period (frobenius K p) a
    (fun i => mem_periodicPts_frobenius_of_algebraic p (a i))
  refine ⟨r * s * 2, max M (4 * Nat.card W), by positivity, fun j hB hj hjrs => ?_⟩
  have hrs : r * s ∣ j := (dvd_mul_right (r * s) 2).trans hjrs
  have hSquarePeriod : 2 ∣ j := (dvd_mul_left 2 (r * s)).trans hjrs
  let F := iterateFrobeniusEquiv K p j
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  let : Finite L := finite_frobeniusFixedField F.toRingHom
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne') (iterateFrobeniusEquiv_def K p j)
  let : Fintype L := Fintype.ofFinite L
  let : IsAlgClosure L K := fixedField_isAlgClosure p j
  have hL : Nat.card L = p ^ j := natCard_iterateFrobenius_fixedField p hj
  have hlarge : max M (4 * Nat.card W) ≤ Nat.card L := by
    rw [hL]
    exact hB.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hH' : map F.toRingHom H = H := by
    apply iterateFrobenius_map_polynomial_of_dvd p ((dvd_mul_right r s).trans hrs)
    exact hH H (Finset.mem_singleton_self H)
  have ha' : F ∘ a = a := by
    funext i
    change (iterateFrobenius K p j) (a i) = a i
    rw [coe_iterateFrobenius]
    exact (hsFix i).trans_dvd ((dvd_mul_left s r).trans hrs)
  have hSquare : ∃ b : ℕ, Nat.card L = b ^ 2 := by
    obtain ⟨i, hi⟩ := hSquarePeriod
    exact ⟨p ^ i, by rw [hL, hi, mul_comm, pow_mul]⟩
  have lower := radial_count F H R a hH' ha' ha hd hRa (hM F ((le_max_left _ _).trans hlarge) hSquare)
    ((le_max_right _ _).trans hlarge)
  change Nat.card L ^ (n + 1) ≤
    4 * Nat.card {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} at lower
  rw [hL] at lower
  let Y := {z : Option (Fin (n + 1)) → K // (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z}
  let : Finite Y := finite_fixed_affine_points p {z | eval z H = 0 ∧ eval z R ≠ 0} hj
  let incl : {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} → Y :=
    fun z => ⟨L.subtype ∘ z.1, z.2, funext fun i => (z.1 i).2⟩
  refine lower.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective incl ?_))
  intro x y h
  apply Subtype.ext
  funext i
  exact L.subtype.injective (congrFun (congrArg (fun z : Y => z.1) h) i)

/-- Weak Lang–Weil by plane sections through a smooth point. The choice of
axis is immaterial, and all coefficients and the smooth point are rational
simultaneously along a subsequence of field extensions. -/
theorem hypersurfacePointLowerBound_of_radial_slices {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] :
    HypersurfacePointLowerBound K p := by
  intro s H R hH hR hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨i, a, ha, hd, hRa⟩ := exists_hypersurface_smooth_zero p hH hR
  let e := Equiv.swap (none : Option (Fin (n + 1))) i
  let H' := rename e H
  have he : e ∘ e = id := funext fun j => Equiv.swap_apply_self _ _ j
  have hrename (P : MvPolynomial (Option (Fin (n + 1))) K) :
      eval (a ∘ e) (rename e P) = eval a P := by
    rw [eval_rename, Function.comp_assoc, he, Function.comp_id]
  have hd' : eval (a ∘ e) (pderiv none H') ≠ 0 := by
    have he' : e i = none := Equiv.swap_apply_right _ _
    rw [← he', show H' = rename e H from rfl, pderiv_rename e.injective, hrename]
    exact hd
  obtain ⟨r, B, hr, hcount⟩ := radial_growth p H' (rename e R) (a ∘ e) ((hrename H).trans ha) hd'
    ((hrename R).symm ▸ hRa)
  refine ⟨4, r, B, by decide, hr, fun j hB hj hjr => (hcount j hB hj hjr).trans ?_⟩
  apply Nat.mul_le_mul_left
  let F := iterateFrobenius K p j
  let X := {z : Option (Fin (n + 1)) → K // (eval z H' = 0 ∧ eval z (rename e R) ≠ 0) ∧ F ∘ z = z}
  let Y := {z : Option (Fin (n + 1)) → K // (eval z H = 0 ∧ eval z R ≠ 0) ∧ F ∘ z = z}
  let : Finite Y := finite_fixed_affine_points p {z | eval z H = 0 ∧ eval z R ≠ 0} hj
  let incl : X → Y := fun z => ⟨z.1 ∘ e, ⟨(eval_rename e z.1 H).symm.trans z.2.1.1,
    (eval_rename e z.1 R) ▸ z.2.1.2⟩, by rw [← Function.comp_assoc, z.2.2]⟩
  apply Nat.card_le_card_of_injective incl
  intro x y h
  apply Subtype.ext
  funext j
  have hh : x.1 (e (e.symm j)) = y.1 (e (e.symm j)) := congrFun (congrArg (fun z : Y => z.1) h) _
  simpa only [Equiv.apply_symm_apply] using hh

end OMA.KacQuasifree.H1

theorem OMA.solution : OMA.R_mo_289073_R1.H1 := by
  intro p
  let : Fact p.1.Prime := ⟨p.2⟩
  let K := AlgebraicClosure (ZMod p.1)
  exact fun {n d} => OMA.KacQuasifree.H1.primeOpenPointLowerBound_of_hypersurfacePointLowerBound
    (K := K) p.1 (OMA.KacQuasifree.H1.hypersurfacePointLowerBound_of_radial_slices p.1)
    (n := n) (d := d)
