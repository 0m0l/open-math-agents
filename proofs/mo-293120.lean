import OMAStatements.S_mo_293120
import Mathlib

open TensorProduct

noncomputable def OMA.gact293120 {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K]
    [Algebra k A] (g : K ≃ₐ[k] K) : (A ⊗[k] K) ≃ₐ[k] (A ⊗[k] K) :=
  Algebra.TensorProduct.congr AlgEquiv.refl g

noncomputable instance OMA.gmsa293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] : MulSemiringAction (K ≃ₐ[k] K) (A ⊗[k] K) where
  smul g x := OMA.gact293120 g x
  one_smul x := by
    change OMA.gact293120 1 x = x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a b => simp [OMA.gact293120]
    | add x y hx hy => rw [map_add, hx, hy]
  mul_smul g h x := by
    change OMA.gact293120 (g * h) x = OMA.gact293120 g (OMA.gact293120 h x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [OMA.gact293120]
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  smul_zero g := map_zero (OMA.gact293120 g)
  smul_add g := map_add (OMA.gact293120 g)
  smul_one g := map_one (OMA.gact293120 g)
  smul_mul g := map_mul (OMA.gact293120 g)

theorem OMA.smul_def293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (g : K ≃ₐ[k] K) (x : A ⊗[k] K) :
    g • x = OMA.gact293120 g x := rfl

instance OMA.scc293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] : SMulCommClass (K ≃ₐ[k] K) A (A ⊗[k] K) where
  smul_comm g a x := by
    rw [OMA.smul_def293120, OMA.smul_def293120, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    show OMA.gact293120 g (a ⊗ₜ 1) = a ⊗ₜ 1
    simp [OMA.gact293120]

theorem OMA.stab293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [Algebra.IsIntegral k K] (x : A ⊗[k] K) :
    IsOpen (MulAction.stabilizer (K ≃ₐ[k] K) x : Set (K ≃ₐ[k] K)) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    have h0 : (MulAction.stabilizer (K ≃ₐ[k] K) (0 : A ⊗[k] K) : Set (K ≃ₐ[k] K)) = Set.univ := by
      ext g; simp [MulAction.mem_stabilizer_iff]
    rw [h0]; exact isOpen_univ
  | tmul a b =>
    refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := k) b)
    intro g hg
    simp only [MulAction.mem_stabilizer_iff] at hg ⊢
    rw [OMA.smul_def293120]
    simp only [OMA.gact293120, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    exact congrArg (fun z => a ⊗ₜ[k] z) hg
  | add x y hx hy =>
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ x ⊓ MulAction.stabilizer _ y) ?_
      (hx.inter hy)
    intro g hg
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg ⊢
    rw [smul_add, hg.1, hg.2]

theorem OMA.inv293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K] :
    Algebra.IsInvariant A (A ⊗[k] K) (K ≃ₐ[k] K) := by
  classical
  constructor
  intro x hx
  let bA := Module.Basis.ofVectorSpace k A
  let Φ : A ⊗[k] K ≃ₗ[k] (_ →₀ K) :=
    (TensorProduct.congr bA.repr (LinearEquiv.refl k K)).trans
      (TensorProduct.finsuppScalarLeft k K _)
  have hΦt : ∀ (a : A) (c : K) i, Φ (a ⊗ₜ c) i = bA.repr a i • c := by
    intro a c i
    simp [Φ]
  have hΦ : ∀ (g : K ≃ₐ[k] K) (y : A ⊗[k] K) i, Φ (g • y) i = g (Φ y i) := by
    intro g y i
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [OMA.smul_def293120]
      simp only [OMA.gact293120, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      rw [hΦt, hΦt]
      simp
    | add y z hy hz => rw [smul_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        hy, hz, map_add]
  have hfix : ∀ i, Φ x i ∈ (⊥ : IntermediateField k K) := fun i =>
    (InfiniteGalois.mem_bot_iff_fixed _).2 (fun g => by rw [← hΦ, hx])
  choose r hr using fun i => IntermediateField.mem_bot.1 (hfix i)
  let a : A := ∑ i ∈ (Φ x).support, r i • bA i
  refine ⟨a, Φ.injective ?_⟩
  ext i
  show Φ (a ⊗ₜ 1) i = _
  rw [hΦt]
  simp only [a, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hi : i ∈ (Φ x).support
  · simp [Finset.sum_ite_eq, hi, ← hr i, Algebra.smul_def]
  · have h0 : Φ x i = 0 := Finsupp.notMem_support_iff.1 hi
    simp [hi, h0]

theorem OMA.galtrans293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K] (p q : PrimeSpectrum (A ⊗[k] K))
    (h : PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) p =
        PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) q) :
    ∃ e : K ≃ₐ[k] K, PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toRingHom p = q := by
  letI : TopologicalSpace (A ⊗[k] K) := ⊥
  haveI : DiscreteTopology (A ⊗[k] K) := ⟨rfl⟩
  haveI : ContinuousSMul (K ≃ₐ[k] K) (A ⊗[k] K) :=
    continuousSMul_iff_stabilizer_isOpen.2 OMA.stab293120
  haveI := OMA.inv293120 (A := A) (k := k) (K := K)
  have h' : p.asIdeal.under A = q.asIdeal.under A := congrArg PrimeSpectrum.asIdeal h
  obtain ⟨g, hg⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := K ≃ₐ[k] K)
      p.asIdeal q.asIdeal h'
  refine ⟨g⁻¹, ?_⟩
  ext1
  rw [PrimeSpectrum.comap_asIdeal, hg, Ideal.pointwise_smul_eq_comap]
  rfl

theorem OMA.inj293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (E : IntermediateField k K) [IsPurelyInseparable E K] :
    Function.Injective (PrimeSpectrum.comap
      (Algebra.TensorProduct.map (AlgHom.id k A) E.val).toRingHom) := by
  have key := PrimeSpectrum.isHomeomorph_comap_tensorProductMap_of_isPurelyInseparable
    (R := k) (K := E) (S := A) K
  have heq : (Algebra.TensorProduct.map (AlgHom.id k A) E.val).toRingHom =
      (Algebra.TensorProduct.comm k K A).toRingHom.comp
        (((Algebra.TensorProduct.map (Algebra.ofId E K) (AlgHom.id k A))).toRingHom.comp
        (Algebra.TensorProduct.comm k A E).toRingHom) := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.ofId_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [heq]
  simp only [PrimeSpectrum.comap_comp]
  exact (PrimeSpectrum.isHomeomorph_comap_of_bijective
      (Algebra.TensorProduct.comm k A E).bijective).injective.comp
    (key.injective.comp (PrimeSpectrum.isHomeomorph_comap_of_bijective
      (Algebra.TensorProduct.comm k K A).bijective).injective)

theorem OMA.part2_293120 {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [Normal k K] (p q : PrimeSpectrum (A ⊗[k] K))
    (h : PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) p =
        PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) q) :
    ∃ e : K ≃ₐ[k] K, PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toRingHom p = q := by
  let E := separableClosure k K
  let ι := (Algebra.TensorProduct.map (AlgHom.id k A) E.val).toRingHom
  have hι : ι.comp (algebraMap A (A ⊗[k] E)) = algebraMap A (A ⊗[k] K) :=
    RingHom.ext fun a => by simp [ι]
  obtain ⟨σ, hσ⟩ := OMA.galtrans293120 (K := E) (A := A) (PrimeSpectrum.comap ι p)
    (PrimeSpectrum.comap ι q) (by
      rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hι]
      exact h)
  have hcomm : (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A)
      (σ.liftNormal K)).toRingHom.comp ι =
      ι.comp (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ).toRingHom := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      show (a ⊗ₜ[k] (σ.liftNormal K) (algebraMap E K b)) = a ⊗ₜ[k] (algebraMap E K (σ b))
      congr 1
      exact AlgEquiv.liftNormal_commutes σ K b
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨σ.liftNormal K, OMA.inj293120 E ?_⟩
  change PrimeSpectrum.comap ι _ = PrimeSpectrum.comap ι q
  rw [← hσ, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomm]

open TensorProduct in
theorem OMA.aux293120_part1 {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K]
    [Algebra k A] :
    Topology.IsQuotientMap (PrimeSpectrum.comap (algebraMap A (A ⊗[k] K))) := by
  have hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A (A ⊗[k] K))) :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  exact (PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field).isQuotientMap
    (PrimeSpectrum.continuous_comap _) hs

open Polynomial in
theorem OMA.aux293120_part3 :
    (let K := RatFunc ℚ
     let f : ℚ[X] →+* K[X] := Polynomial.mapRingHom (algebraMap ℚ K)
     ∃ p q : PrimeSpectrum K[X], p.asIdeal = ⊥ ∧ q.asIdeal ≠ ⊥ ∧
       PrimeSpectrum.comap f p = PrimeSpectrum.comap f q ∧
       ∀ e : K[X] ≃+* K[X], PrimeSpectrum.comap e.toRingHom p ≠ q) := by
  intro K f
  let T : K := RatFunc.X
  have hirr : Irreducible (X - C T : K[X]) := irreducible_of_degree_eq_one (degree_X_sub_C T)
  have hprime : (Ideal.span {(X - C T : K[X])}).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero T)).mpr hirr.prime
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨_, hprime⟩, rfl, ?_, ?_, ?_⟩
  · intro h
    have : (X - C T : K[X]) ∈ (⊥ : Ideal K[X]) := by
      rw [← h]; exact Ideal.subset_span rfl
    simpa using (X_sub_C_ne_zero T) (by simpa using this)
  · ext g
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Submodule.mem_bot]
    constructor
    · intro h
      rw [h]; exact Ideal.zero_mem _
    · intro h
      rw [Ideal.mem_span_singleton, dvd_iff_isRoot] at h
      simp only [f, Polynomial.coe_mapRingHom, IsRoot, eval_map_algebraMap] at h
      have hg : g = 0 := by
        rw [Polynomial.aeval_def] at h
        let φ : ℚ[X] →+* K := algebraMap ℚ[X] K
        have h1 := Polynomial.hom_eval₂ g (Polynomial.C) φ Polynomial.X
        rw [Polynomial.eval₂_C_X] at h1
        have h2 : φ.comp Polynomial.C = algebraMap ℚ K := RingHom.ext_rat _ _
        have h3 : φ Polynomial.X = T := RatFunc.algebraMap_X
        rw [h2, h3, h] at h1
        exact (IsFractionRing.injective ℚ[X] K) (by rw [h1, map_zero])
      rw [hg, map_zero]
  · intro e h
    have h2 := congrArg PrimeSpectrum.asIdeal h
    simp only [PrimeSpectrum.comap_asIdeal] at h2
    rw [Ideal.comap_bot_of_injective e.toRingHom e.injective] at h2
    have : (X - C T : K[X]) ∈ (⊥ : Ideal K[X]) := by
      rw [h2]; exact Ideal.subset_span rfl
    exact (X_sub_C_ne_zero T) (by simpa using this)

theorem OMA.solution : type_of% @OMA.S_mo_293120.main :=
  ⟨fun {_ _ _} _ _ _ _ _ => OMA.aux293120_part1,
   fun {_ _ _} _ _ _ _ _ _ p q h => OMA.part2_293120 p q h,
   OMA.aux293120_part3⟩
