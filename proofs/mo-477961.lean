import OMAStatements.S_mo_477961
open Set Topology Filter Metric

namespace MF

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def lin (a b t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (Real.exp (a * t) * z.1, Real.exp (b * t) * z.2)
def box : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1
def ray : Set (ℝ × ℝ) := Ici 0 ×ˢ {0}

/-- A flow with a strict Lyapunov function, finitely many fixed points, and linear charts:
sink (-1,-1), source (1,1), saddle (-1,1). -/
structure Sys (S : Type) [TopologicalSpace S] where
  φ : ℝ → S → S
  cont : Continuous (fun p : ℝ × S => φ p.1 p.2)
  zero : ∀ x, φ 0 x = x
  add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  f : S → ℝ
  fcont : Continuous f
  I : Type
  fin : Finite I
  p : I → S
  pinj : Function.Injective p
  pfix : ∀ i t, φ t (p i) = p i
  dec : ∀ x, (∀ i, x ≠ p i) → StrictAnti (fun t => f (φ t x))
  a : I → ℝ
  b : I → ℝ
  sgn : ∀ i, (a i = -1 ∧ b i = -1) ∨ (a i = 1 ∧ b i = 1) ∨ (a i = -1 ∧ b i = 1)
  χ : I → ℝ × ℝ → S
  χemb : ∀ i, IsOpenEmbedding (fun z : box => χ i z)
  χ0 : ∀ i, χ i 0 = p i
  χflow : ∀ i z t, z ∈ box → lin (a i) (b i) t z ∈ box → φ t (χ i z) = χ i (lin (a i) (b i) t z)

/-- A cell structure on a surface: faces T, edges ν e (0, ·), vertices v. -/
structure Cells (S : Type) [TopologicalSpace S] where
  V : Type
  O : Type
  M : Type
  finV : Finite V
  finO : Finite O
  finM : Finite M
  v : V → S
  vinj : Function.Injective v
  T : M → Set S
  Tdisj : ∀ m m' x, x ∈ T m → x ∈ T m' → m = m'
  Tchart : ∀ m, ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ range μ = T m
  ν : O → ℝ × ℝ → S
  νemb : ∀ e, IsOpenEmbedding (ν e)
  mp : O → M
  mn : O → M
  νpos : ∀ e h t, 0 < h → ν e (h, t) ∈ T (mp e)
  νneg : ∀ e h t, h < 0 → ν e (h, t) ∈ T (mn e)
  cover : ∀ x, (∃ i, v i = x) ∨ (∃ e t, ν e (0, t) = x) ∨ ∃ m, x ∈ T m
  vT : ∀ i m, v i ∉ T m
  vO : ∀ i e t, v i ≠ ν e (0, t)
  OT : ∀ e t m, ν e (0, t) ∉ T m
  OO : ∀ e e' t t', ν e (0, t) = ν e' (0, t') → e = e'
  facepos : ∀ e, ∃ μ κ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ IsOpenEmbedding κ ∧ range μ = T (mp e) ∧
    range κ = T (mp e) \ (μ '' ray) ∧ κ '' {z | z.1 < 0} = ν e '' {z | 0 < z.1} ∧
    ∀ t, ν e (0, t) ∉ closure (μ '' ray)
  faceneg : ∀ e, ∃ μ κ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ IsOpenEmbedding κ ∧ range μ = T (mn e) ∧
    range κ = T (mn e) \ (μ '' ray) ∧ κ '' {z | z.1 < 0} = ν e '' {z | z.1 < 0} ∧
    ∀ t, ν e (0, t) ∉ closure (μ '' ray)
  a : O → V
  b : O → V
  lima : ∀ e, Tendsto (fun t => ν e (0, t)) atBot (𝓝 (v (a e)))
  limb : ∀ e, Tendsto (fun t => ν e (0, t)) atTop (𝓝 (v (b e)))
  raya : ∀ e, ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = v (a e) ∧
    μ '' ray = insert (v (a e)) (range fun t => ν e (0, t))
  rayb : ∀ e, ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = v (b e) ∧
    μ '' ray = insert (v (b e)) (range fun t => ν e (0, t))
  vchart : ∀ i, ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = v i

/-- No two loops cross exactly once, the crossing being the one at the middle of an edge. -/
def NoCross {S : Type} [TopologicalSpace S] (K : Cells S) : Prop :=
  ∀ (e : K.O) (C D : ℝ → S), Continuous C → Continuous D → (∀ t, C (t + 1) = C t) →
    (∀ t, D (t + 1) = D t) →
    (∃ ε > 0, ∀ t, |t| < ε → C t = K.ν e (0, t) ∧ D t = K.ν e (t, 0)) →
    (∀ s t, C s = D t → (∃ n : ℤ, s = n) ∧ ∃ n : ℤ, t = n) → False

/-- Local data at the critical points of the height u on the level surface g = c. -/
structure Loc (Ω : Set E3) (g : E3 → ℝ) (c : ℝ) (u : E3) where
  I : Type
  fin : Finite I
  p : I → E3
  pinj : Function.Injective p
  pmem : ∀ i, p i ∈ Ω ∧ g (p i) = c
  crit : ∀ x ∈ Ω, g x = c → (∃ r : ℝ, ∀ w, fderiv ℝ g x w = r * inner ℝ u w) → ∃ i, x = p i
  a : I → ℝ
  b : I → ℝ
  sgn : ∀ i, (a i = -1 ∧ b i = -1) ∨ (a i = 1 ∧ b i = 1) ∨ (a i = -1 ∧ b i = 1)
  F : I → OpenPartialHomeomorph E3 (ℝ × ℝ × ℝ)
  src : ∀ i, p i ∈ (F i).source ∧ (F i).source ⊆ Ω
  F0 : ∀ i, F i (p i) = (0, 0, c)
  Fg : ∀ i, ∀ x ∈ (F i).source, (F i x).2.2 = g x
  smooth : ∀ i, ContDiffOn ℝ 2 (F i) (F i).source
  smooth_symm : ∀ i, ContDiffOn ℝ 2 (F i).symm (F i).target
  desc : ∀ i, ∀ y ∈ (F i).target, y.2.2 = c → (y.1, y.2.1) ≠ (0, 0) →
    inner ℝ u (fderiv ℝ (F i).symm y (a i * y.1, b i * y.2.1, 0)) < 0

end MF

namespace H1

open Polynomial in
/-- In characteristic zero an element of a finitely generated field with zero differential
is algebraic. -/
theorem isAlgebraic_of_D_eq_zero {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] (g : K) (hg : KaehlerDifferential.D k K g = 0) :
    IsAlgebraic k g := by
  by_contra htr
  have hinj : Function.Injective (aeval g : k[X] →ₐ[k] K) :=
    transcendental_iff_injective.mp htr
  let : Algebra k[X] K := (aeval g : k[X] →ₐ[k] K).toRingHom.toAlgebra
  have hmap : ∀ p : k[X], algebraMap k[X] K p = aeval g p := fun _ => rfl
  have : IsScalarTower k k[X] K :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [hmap, Polynomial.algebraMap_eq, aeval_C]
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : Algebra (FractionRing k[X]) K := FractionRing.liftAlgebra k[X] K
  have : IsScalarTower k[X] (FractionRing k[X]) K :=
    FractionRing.isScalarTower_liftAlgebra k[X] K
  have : Algebra.EssFiniteType k[X] K := Algebra.EssFiniteType.of_comp k k[X] K
  have : Algebra.EssFiniteType (FractionRing k[X]) K :=
    Algebra.EssFiniteType.of_comp k[X] (FractionRing k[X]) K
  have : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective k[X] (FractionRing k[X]))
  have : Algebra.FormallySmooth (FractionRing k[X]) K :=
    Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth k[X] (FractionRing k[X]) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallySmooth k[X] K :=
    Algebra.FormallySmooth.comp k[X] (FractionRing k[X]) K
  have hz : KaehlerDifferential.mapBaseChange k k[X] K
      ((1 : K) ⊗ₜ[k[X]] KaehlerDifferential.D k k[X] X) = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, hmap, aeval_X, hg,
      smul_zero]
  obtain ⟨y, hy⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k k[X] K _).mp hz
  rw [Subsingleton.elim y 0, map_zero] at hy
  have h1 := congrArg (fun t => TensorProduct.rid k[X] K
    (LinearMap.lTensor K (KaehlerDifferential.polynomialEquiv k).toLinearMap t)) hy
  simp at h1

/-- For every prime of `A`, a function with zero differential satisfies a nonzero polynomial
equation modulo that prime. -/
theorem exists_poly_mem {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (g : A) (hg : KaehlerDifferential.D k A g = 0)
    (p : Ideal A) [p.IsPrime] : ∃ q : Polynomial k, q ≠ 0 ∧ Polynomial.aeval g q ∈ p := by
  have : Algebra.EssFiniteType k p.ResidueField := Algebra.EssFiniteType.comp k A _
  have h0 : KaehlerDifferential.D k p.ResidueField (algebraMap A p.ResidueField g) = 0 := by
    rw [← KaehlerDifferential.map_D k k A p.ResidueField g, hg, map_zero]
  obtain ⟨q, hq, hq0⟩ := isAlgebraic_of_D_eq_zero _ h0
  refine ⟨q, hq, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply] at hq0
  exact Ideal.algebraMap_residueField_eq_zero.mp hq0

/-- A function with zero differential on an affine scheme of finite type over a field of
characteristic zero takes finitely many values at rational points. -/
theorem finite_values {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (g : A) (hg : KaehlerDifferential.D k A g = 0) :
    {r : k | ∃ φ : A →ₐ[k] k, φ g = r}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have H : ∀ p : Ideal A, ∃ q : Polynomial k,
      p.IsPrime → q ≠ 0 ∧ Polynomial.aeval g q ∈ p := by
    intro p
    by_cases hp : p.IsPrime
    · obtain ⟨q, hq⟩ := exists_poly_mem g hg p
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose q hq using H
  refine ((minimalPrimes.finite_of_isNoetherianRing A).biUnion
    (t := fun p => {r : k | p.IsPrime ∧ (q p).IsRoot r}) ?_).subset ?_
  · intro p _
    by_cases hp : p.IsPrime
    · exact (Polynomial.finite_setOfPred_isRoot (hq p hp).1).subset fun r hr => hr.2
    · exact Set.finite_empty.subset fun r hr => hp hr.1
  · rintro r ⟨φ, rfl⟩
    have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
      (J := RingHom.ker φ) bot_le
    have hpp : p.IsPrime := hp.1.1
    refine Set.mem_biUnion hp ⟨hpp, ?_⟩
    have h2 : φ (Polynomial.aeval g (q p)) = 0 := hle (hq p hpp).2
    rw [← Polynomial.aeval_algHom_apply] at h2
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h2

/-- Chain rule for the universal derivation along a polynomial map. -/
theorem D_algHom {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (P : MvPolynomial (Fin n) k) :
    KaehlerDifferential.D k A (f P) =
      ∑ i, f (MvPolynomial.pderiv i P) • KaehlerDifferential.D k A (f (MvPolynomial.X i)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [MvPolynomial.pderiv_X_of_ne hij.symm]
      · simp

/-- The quotient rule: where all derivative numerators vanish the quotient has zero differential. -/
theorem D_quotient_eq_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (N D : MvPolynomial (Fin n) k) (s : A)
    (hs : s * f D = 1)
    (h : ∀ i, f (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D) = 0) :
    KaehlerDifferential.D k A (f N * s) = 0 := by
  have hDs : KaehlerDifferential.D k A s = -(s * s) • KaehlerDifferential.D k A (f D) := by
    have h1 := congrArg (KaehlerDifferential.D k A) hs
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
    have h2 := congrArg (fun t => s • t) h1
    simp only [smul_add, smul_smul, hs, one_smul, smul_zero] at h2
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h2
  have key : KaehlerDifferential.D k A (f N * s) =
      (s * s) • (f D • KaehlerDifferential.D k A (f N) -
        f N • KaehlerDifferential.D k A (f D)) := by
    rw [Derivation.leibniz, hDs, smul_sub, smul_smul, smul_smul, smul_smul]
    have e : s * s * f D = s := by rw [mul_assoc, hs, mul_one]
    rw [e, mul_neg, neg_smul, mul_comm (f N) (s * s)]
    abel
  rw [key, D_algHom f N, D_algHom f D, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [smul_smul, smul_smul, ← sub_smul]
  have := h i
  rw [map_sub, map_mul, map_mul] at this
  rw [mul_comm (f D), this, zero_smul]

/-- The values of `N / D` at the points where `D` is nonzero and every coordinate derivative of
`N / D` vanishes form a finite set. -/
theorem finite_critical_values {n : ℕ} (N D : MvPolynomial (Fin n) ℝ) :
    {r : ℝ | ∃ x : Fin n → ℝ, MvPolynomial.eval x D ≠ 0 ∧
      (∀ i, MvPolynomial.eval x
        (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D) = 0) ∧
      MvPolynomial.eval x N / MvPolynomial.eval x D = r}.Finite := by
  let S : Set (MvPolynomial (Option (Fin n)) ℝ) :=
    insert (MvPolynomial.X none * MvPolynomial.rename some D - 1)
      (Set.range fun i => MvPolynomial.rename some
        (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D))
  let I : Ideal (MvPolynomial (Option (Fin n)) ℝ) := Ideal.span S
  let f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] (MvPolynomial (Option (Fin n)) ℝ ⧸ I) :=
    (Ideal.Quotient.mkₐ ℝ I).comp (MvPolynomial.rename some)
  let s : MvPolynomial (Option (Fin n)) ℝ ⧸ I := Ideal.Quotient.mkₐ ℝ I (MvPolynomial.X none)
  have hs : s * f D = 1 := by
    have h1 : Ideal.Quotient.mkₐ ℝ I
        (MvPolynomial.X none * MvPolynomial.rename some D - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, map_mul, map_one] at h1
    exact sub_eq_zero.mp h1
  have hf : ∀ i, f (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  refine (finite_values (f N * s) (D_quotient_eq_zero f N D s hs hf)).subset ?_
  rintro r ⟨x, hx, hcrit, rfl⟩
  let e : MvPolynomial (Option (Fin n)) ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval fun o => o.elim (MvPolynomial.eval x D)⁻¹ x
  have he : ∀ P : MvPolynomial (Fin n) ℝ, e (MvPolynomial.rename some P) =
      MvPolynomial.eval x P := by
    intro P
    simp only [e, MvPolynomial.aeval_rename]
    rw [← MvPolynomial.coe_aeval_eq_eval]
    rfl
  have he0 : e (MvPolynomial.X none) = (MvPolynomial.eval x D)⁻¹ := by
    simp [e]
  have hker : ∀ a ∈ I, e a = 0 := by
    intro a ha
    have hle : I ≤ RingHom.ker e := by
      refine Ideal.span_le.mpr ?_
      rintro b (rfl | ⟨i, rfl⟩)
      · change e _ = 0
        rw [map_sub, map_mul, map_one, he, he0, inv_mul_cancel₀ hx, sub_self]
      · change e _ = 0
        rw [he]
        exact hcrit i
    exact hle ha
  refine ⟨Ideal.Quotient.liftₐ I e hker, ?_⟩
  rw [map_mul]
  change e (MvPolynomial.rename some N) * e (MvPolynomial.X none) = _
  rw [he, he0, div_eq_mul_inv]

end H1

namespace H2

open Set Metric Topology Filter
open scoped NNReal

section ode

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two integral curves of a Lipschitz field that agree at time `s` agree at time `t`. -/
theorem ode_unique {V : F → F} {K : ℝ≥0} (hV : LipschitzWith K V) {α β : ℝ → F} {s t : ℝ}
    (hα : ∀ u ∈ uIcc s t, HasDerivAt α (V (α u)) u)
    (hβ : ∀ u ∈ uIcc s t, HasDerivAt β (V (β u)) u) (h : α s = β s) : α t = β t := by
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at hα hβ
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ) (K := K)
      (fun _ _ => hV.lipschitzOnWith)
      (HasDerivAt.continuousOn hα)
      (fun u hu => (hα u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (HasDerivAt.continuousOn hβ)
      (fun u hu => (hβ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      h (right_mem_Icc.2 hst)
  · rw [uIcc_of_ge hst] at hα hβ
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => univ) (K := K)
      (fun _ _ => hV.lipschitzOnWith)
      (HasDerivAt.continuousOn hα)
      (fun u hu => (hα u (Ioc_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (HasDerivAt.continuousOn hβ)
      (fun u hu => (hβ u (Ioc_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      h (left_mem_Icc.2 hst)

/-- A bounded Lipschitz field has a jointly continuous flow on a ball and time interval of any
size. -/
theorem box_flow [CompleteSpace F] {V : F → F} {K L : ℝ≥0} (hV : LipschitzWith K V)
    (hL : ∀ x, ‖V x‖ ≤ L) (r : ℝ≥0) :
    ∃ α : F × ℝ → F, (∀ x ∈ closedBall (0 : F) r, α (x, 0) = x ∧
      ∀ t ∈ Ioo (-(r : ℝ)) r, HasDerivAt (fun t => α (x, t)) (V (α (x, t))) t) ∧
      ContinuousOn α (closedBall (0 : F) r ×ˢ Icc (-(r : ℝ)) r) := by
  have h0 : (0 : ℝ) ∈ Icc (-(r : ℝ)) r := ⟨by simp, by simp⟩
  have hp : IsPicardLindelof (fun _ => V) (⟨0, h0⟩ : Icc (-(r : ℝ)) r) (0 : F)
      (L * r + r) r L K :=
    IsPicardLindelof.of_time_independent (fun x _ => hL x) hV.lipschitzOnWith (by simp)
  obtain ⟨α, h1, h2⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  exact ⟨α, fun x hx => ⟨(h1 x hx).1, fun t ht =>
    ((h1 x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩, h2⟩

end ode

/-- A smooth cutoff on the line: zero up to `a`, one on `[b, n]`, zero from `n + 1` on. -/
theorem cutoff {a b : ℝ} (hab : a < b) (n : ℝ) : ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧
    (∀ s, s ≤ a → χ s = 0) ∧ (∀ s, n + 1 ≤ s → χ s = 0) ∧
    (∀ s, b ≤ s → s ≤ n → χ s = 1) ∧ ∃ K, LipschitzWith K χ := by
  have hd : 0 < b - a := sub_pos.2 hab
  let χ : ℝ → ℝ := fun s =>
    Real.smoothTransition ((s - a) / (b - a)) * Real.smoothTransition (n + 1 - s)
  have h1 : ContDiff ℝ 1 χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have h2 : ∀ s, s ≤ a → χ s = 0 := fun s hs => by
    have : Real.smoothTransition ((s - a) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hd.le)
    simp [χ, this]
  have h3 : ∀ s, n + 1 ≤ s → χ s = 0 := fun s hs => by
    have : Real.smoothTransition (n + 1 - s) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [χ, this]
  refine ⟨χ, h1, h2, h3, fun s hb hn => ?_, ?_⟩
  · have e1 : Real.smoothTransition ((s - a) / (b - a)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
    have e2 : Real.smoothTransition (n + 1 - s) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [χ, e1, e2]
  · refine ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) ?_ h1 one_ne_zero
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := n + 1)) fun s hs => ?_
    rcases le_or_gt s a with h | h
    · exact h2 s h
    · exact h3 s (le_of_not_ge fun h' => hs ⟨h.le, h'⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sum of squares of the directional derivatives along a fixed basis. -/
noncomputable def sq (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, (fderiv ℝ f x (Module.finBasis ℝ E i)) ^ 2

/-- The normalised coordinate gradient, along which `f` grows at speed one. -/
noncomputable def w (f : E → ℝ) (x : E) : E :=
  (sq f x)⁻¹ • ∑ i, (fderiv ℝ f x (Module.finBasis ℝ E i)) • Module.finBasis ℝ E i

theorem sq_ne_zero {f : E → ℝ} {x : E} (h : fderiv ℝ f x ≠ 0) : sq f x ≠ 0 := by
  intro h0
  apply h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h0
  apply ContinuousLinearMap.coe_injective
  apply (Module.finBasis ℝ E).ext
  intro i
  simpa using h1 i (Finset.mem_univ i)

theorem fderiv_w {f : E → ℝ} {x : E} (h : fderiv ℝ f x ≠ 0) : fderiv ℝ f x (w f x) = 1 := by
  have : fderiv ℝ f x (w f x) = (sq f x)⁻¹ * sq f x := by
    simp only [w, map_smul, map_sum, smul_eq_mul, sq, pow_two]
  rw [this, inv_mul_cancel₀ (sq_ne_zero h)]

theorem contDiffAt_w {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (h : fderiv ℝ f x ≠ 0) :
    ContDiffAt ℝ 1 (w f) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hi : ∀ i, ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (Module.finBasis ℝ E i)) x :=
    fun i => hd.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ 1 (sq f) x := ContDiffAt.sum fun i _ => (hi i).pow 2
  exact (hs.inv (sq_ne_zero h)).smul (ContDiffAt.sum fun i _ => (hi i).smul contDiffAt_const)

variable {Ω : Set E} {f : E → ℝ}

/-- The cut-off field extends by zero to a bounded Lipschitz field on the whole space. -/
theorem field (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ f ⁻¹' Iic r)) {a N : ℝ}
    (ha : ∀ x ∈ Ω, a ≤ f x → fderiv ℝ f x ≠ 0) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (h0 : ∀ s, s ≤ a → χ s = 0) (h1 : ∀ s, N ≤ s → χ s = 0) :
    ∃ V : E → E, (∃ K, LipschitzWith K V) ∧ (∃ L : ℝ≥0, ∀ x, ‖V x‖ ≤ L) ∧
      (∀ x, x ∉ Ω → V x = 0) ∧ ∀ x ∈ Ω, V x = χ (f x) • w f x := by
  classical
  let V : E → E := fun x => if x ∈ Ω then χ (f x) • w f x else 0
  have hin : ∀ x ∈ Ω, V x = χ (f x) • w f x := fun x hx => if_pos hx
  have hout : ∀ x, x ∉ Ω → V x = 0 := fun x hx => if_neg hx
  have hK : ∀ x, x ∉ Ω ∩ f ⁻¹' Iic N → V x = 0 := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · rw [hin x hxΩ, h1 (f x) (le_of_not_ge fun h => hx ⟨hxΩ, h⟩), zero_smul]
    · exact hout x hxΩ
  have hcs : HasCompactSupport V := HasCompactSupport.intro (hproper N) hK
  have hcd : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hΩ.mem_nhds hx)
      have hev : V =ᶠ[𝓝 x] fun y => χ (f y) • w f y := by
        filter_upwards [hΩ.mem_nhds hx] with y hy using hin y hy
      by_cases hax : a ≤ f x
      · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact (hχ.contDiffAt.comp x (hfx.of_le (by norm_num))).smul
          (contDiffAt_w hfx (ha x hx hax))
      · have hz : V =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hev, hfx.continuousAt.eventually_lt continuousAt_const
            (not_le.1 hax)] with y hy hlt
          rw [hy, h0 _ hlt.le, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq hz
    · have hz : V =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(hproper N).isClosed.isOpen_compl.mem_nhds
          (fun h : x ∈ Ω ∩ f ⁻¹' Iic N => hx h.1)] with y hy using hK y hy
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcd.continuous
  exact ⟨V, hcd.lipschitzWith_of_hasCompactSupport hcs one_ne_zero,
    ⟨C.toNNReal, fun x => (hC x).trans (Real.le_coe_toNNReal C)⟩, hout, hin⟩

/-- For every size `n` a flow box in which `f` grows at unit speed on the levels `[b, n]`. -/
theorem level_box (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ f ⁻¹' Iic r)) {a b : ℝ} (hab : a < b)
    (ha : ∀ x ∈ Ω, a ≤ f x → fderiv ℝ f x ≠ 0) (n : ℕ) :
    ∃ (V : E → E) (K : ℝ≥0) (α : E × ℝ → E), LipschitzWith K V ∧
      (∀ x ∈ Ω, b ≤ f x → f x ≤ n → V x = w f x) ∧
      (∀ x, ‖x‖ ≤ n → α (x, 0) = x) ∧
      (∀ x, ‖x‖ ≤ n → ∀ t ∈ Ioo (-(n : ℝ)) n,
        HasDerivAt (fun t => α (x, t)) (V (α (x, t))) t) ∧
      ContinuousOn α (closedBall (0 : E) n ×ˢ Icc (-(n : ℝ)) n) ∧
      (∀ x ∈ Ω, ‖x‖ ≤ n → b ≤ f x → f x ≤ n → ∀ t ∈ Ioo (-(n : ℝ)) n,
        b ≤ f x + t → f x + t ≤ n → α (x, t) ∈ Ω ∧ f (α (x, t)) = f x + t) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨χ, hχ, h0, h1, h2, Kχ, hKχ⟩ := cutoff hab (n : ℝ)
  obtain ⟨V, ⟨K, hK⟩, ⟨L, hL⟩, hout, hin⟩ := field hΩ hf hproper ha hχ h0 h1
  obtain ⟨α, hα, hαc⟩ := box_flow hK hL (n : ℝ≥0)
  simp only [NNReal.coe_natCast, mem_closedBall_zero_iff] at hα hαc
  refine ⟨V, K, α, hK, fun x hx hb hn => ?_, fun x hx => (hα x hx).1, fun x hx => (hα x hx).2,
    hαc, fun x hx hxn hb hn t ht hbt htn => ?_⟩
  · rw [hin x hx, h2 _ hb hn, one_smul]
  have hsub : ∀ s ∈ Ioo (-(n : ℝ)) n, ∀ u ∈ uIcc s 0, u ∈ Ioo (-(n : ℝ)) n := by
    intro s hs u hu
    have hn0 : (0 : ℝ) ∈ Ioo (-(n : ℝ)) n := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    exact ordConnected_Ioo.uIcc_subset hs hn0 hu
  have hstay : ∀ s ∈ Ioo (-(n : ℝ)) n, α (x, s) ∈ Ω := by
    intro s hs
    by_contra hnot
    have key : (fun u => α (x, u)) 0 = (fun _ : ℝ => α (x, s)) 0 := by
      refine ode_unique hK (α := fun u => α (x, u)) (β := fun _ => α (x, s)) (s := s) (t := 0)
        (fun u hu => (hα x hxn).2 u (hsub s hs u hu))
        (fun u _ => ?_) rfl
      simp only [hout _ hnot]
      exact hasDerivAt_const u _
    simp only [(hα x hxn).1] at key
    exact hnot (key ▸ hx)
  have hder : ∀ s ∈ Ioo (-(n : ℝ)) n,
      HasDerivAt (fun u => f (α (x, u))) (χ (f (α (x, s)))) s := by
    intro s hs
    have hy := hstay s hs
    have hfd : HasFDerivAt f (fderiv ℝ f (α (x, s))) (α (x, s)) :=
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    refine (hfd.comp_hasDerivAt s ((hα x hxn).2 s hs)).congr_deriv ?_
    rw [hin _ hy, map_smul, smul_eq_mul]
    by_cases hay : a ≤ f (α (x, s))
    · rw [fderiv_w (ha _ hy hay), mul_one]
    · rw [h0 _ (not_le.1 hay).le, zero_mul]
  refine ⟨hstay t ht, ?_⟩
  refine ode_unique hKχ (α := fun u => f (α (x, u))) (β := fun u => f x + u) (s := 0) (t := t)
    (fun u hu => hder u (hsub t ht u (uIcc_comm t 0 ▸ hu))) (fun u hu => ?_) ?_
  · have hu' : b ≤ f x + u ∧ f x + u ≤ n := by
      rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
    simp only [h2 _ hu'.1 hu'.2]
    exact (hasDerivAt_id u).const_add (f x)
  · simp [(hα x hxn).1]

/-- Moving points along the flow to a prescribed level `s ≥ b`. -/
theorem transport (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ f ⁻¹' Iic r)) {a b : ℝ} (hab : a < b)
    (ha : ∀ x ∈ Ω, a ≤ f x → fderiv ℝ f x ≠ 0) :
    ∃ G : E → ℝ → E,
      (∀ x ∈ Ω, b ≤ f x → ∀ s, b ≤ s → G x s ∈ Ω ∧ f (G x s) = s) ∧
      (∀ x ∈ Ω, b ≤ f x → G x (f x) = x) ∧
      (∀ x ∈ Ω, b ≤ f x → ∀ s, b ≤ s → ∀ s', b ≤ s' → G (G x s) s' = G x s') ∧
      ContinuousOn (fun p : E × ℝ => G p.1 p.2) {p | p.1 ∈ Ω ∧ b ≤ f p.1 ∧ b ≤ p.2} := by
  choose V K α hV hw hz hd hc hl using level_box hΩ hf hproper hab ha
  let S : E → ℝ → ℝ := fun x s => ‖x‖ + |f x| + |s|
  have hS0 : ∀ x s, 0 ≤ S x s := fun x s => by positivity
  -- consequences of `S x s < n`
  have hS : ∀ {x s} {n : ℕ}, S x s < n → ‖x‖ < n ∧ f x ≤ n ∧ s ≤ n ∧
      s - f x ∈ Ioo (-(n : ℝ)) n := by
    intro x s n h
    have h1 := norm_nonneg x
    have h2 := abs_le.1 (le_refl |f x|)
    have h3 := abs_le.1 (le_refl |s|)
    have h4 := abs_nonneg (f x)
    have h5 := abs_nonneg s
    simp only [S] at h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]
  -- the curve between two levels
  have hcurve : ∀ {x s} {n : ℕ}, x ∈ Ω → b ≤ f x → b ≤ s → S x s < n →
      ∀ u ∈ uIcc 0 (s - f x), u ∈ Ioo (-(n : ℝ)) n ∧ α n (x, u) ∈ Ω ∧
        f (α n (x, u)) = f x + u ∧ b ≤ f x + u ∧ f x + u ≤ n := by
    intro x s n hx hbx hbs hn u hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS hn
    have h6 := norm_nonneg x
    have hu1 : u ∈ Ioo (-(n : ℝ)) n := by
      rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
    have hu2 : b ≤ f x + u ∧ f x + u ≤ n := by
      rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
    have := hl n x hx h1.le hbx h2 u hu1 hu2.1 hu2.2
    exact ⟨hu1, this.1, this.2, hu2.1, hu2.2⟩
  have hstab : ∀ {x s} {n m : ℕ}, x ∈ Ω → b ≤ f x → b ≤ s → S x s < n → n ≤ m →
      α n (x, s - f x) = α m (x, s - f x) := by
    intro x s n m hx hbx hbs hn hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hm : S x s < m := hn.trans_le hnm'
    refine ode_unique (hV m) (α := fun u => α n (x, u)) (β := fun u => α m (x, u)) (s := 0)
      (t := s - f x) (fun u hu => ?_)
      (fun u hu => hd m x (hS hm).1.le u (hcurve hx hbx hbs hm u hu).1) ?_
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hcurve hx hbx hbs hn u hu
      have := hd n x (hS hn).1.le u h1
      rw [hw n _ h2 (h3 ▸ h4) (h3 ▸ h5)] at this
      rw [hw m _ h2 (h3 ▸ h4) (h3 ▸ h5.trans hnm')]
      exact this
    · simp only [hz n x (hS hn).1.le, hz m x (hS hm).1.le]
  let G : E → ℝ → E := fun x s => α (⌊S x s⌋₊ + 1) (x, s - f x)
  have hG : ∀ {x s} {n : ℕ}, x ∈ Ω → b ≤ f x → b ≤ s → S x s < n →
      G x s = α n (x, s - f x) := by
    intro x s n hx hbx hbs hn
    refine hstab hx hbx hbs ?_ (Nat.succ_le_of_lt ((Nat.floor_lt (hS0 x s)).2 hn))
    exact_mod_cast Nat.lt_floor_add_one (S x s)
  have hG1 : ∀ x ∈ Ω, b ≤ f x → ∀ s, b ≤ s → G x s ∈ Ω ∧ f (G x s) = s := by
    intro x hx hbx s hbs
    obtain ⟨n, hn⟩ := exists_nat_gt (S x s)
    obtain ⟨-, h2, h3, -, -⟩ := hcurve hx hbx hbs hn (s - f x) right_mem_uIcc
    rw [hG hx hbx hbs hn]
    exact ⟨h2, by rw [h3]; ring⟩
  refine ⟨G, hG1, ?_, ?_, ?_⟩
  · intro x hx hbx
    obtain ⟨n, hn⟩ := exists_nat_gt (S x (f x))
    rw [hG hx hbx hbx hn, sub_self]
    exact hz n x (hS hn).1.le
  · intro x hx hbx s hbs s' hbs'
    obtain ⟨hy, hfy⟩ := hG1 x hx hbx s hbs
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max (S x s) (S x s')) (S (G x s) s'))
    have hn1 : S x s < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
    have hn2 : S x s' < n := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
    have hn3 : S (G x s) s' < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hby : b ≤ f (G x s) := hfy.symm ▸ hbs
    rw [hG hy hby hbs' hn3, hG hx hbx hbs' hn2]
    have key := ode_unique (hV n) (α := fun u => α n (G x s, u))
      (β := fun u => α n (x, u + (s - f x))) (s := 0) (t := s' - f (G x s))
      (fun u hu => hd n _ (hS hn3).1.le u (hcurve hy hby hbs' hn3 u hu).1)
      (fun u hu => ?_) ?_
    · rw [key, hfy]
      congr 2
      ring
    · obtain ⟨-, -, -, h1, h2⟩ := hS hn1
      obtain ⟨-, -, -, h3, h4⟩ := hS hn2
      rw [hfy] at hu
      have hu1 : u + (s - f x) ∈ Ioo (-(n : ℝ)) n := by
        rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
      exact (hd n x (hS hn1).1.le _ hu1).comp_add_const u (s - f x)
    · simp only [hz n _ (hS hn3).1.le, zero_add]
      exact hG hx hbx hbs hn1
  · rintro ⟨x, s⟩ ⟨hx, hbx, hbs⟩
    simp only at hx hbx hbs
    obtain ⟨n, hn⟩ := exists_nat_gt (S x s)
    set D : Set (E × ℝ) := {p | p.1 ∈ Ω ∧ b ≤ f p.1 ∧ b ≤ p.2} with hD
    have hfc : ContinuousWithinAt (fun p : E × ℝ => f p.1) D (x, s) :=
      ((hf.contDiffAt (hΩ.mem_nhds hx)).continuousAt.comp
        (f := fun p : E × ℝ => p.1) continuousAt_fst).continuousWithinAt
    have hSc : ContinuousWithinAt (fun p : E × ℝ => S p.1 p.2) D (x, s) :=
      (continuousWithinAt_fst.norm.add hfc.abs).add continuousWithinAt_snd.abs
    have hαc : ContinuousAt (α n) (x, s - f x) := by
      refine (hc n).continuousAt (prod_mem_nhds ?_ ?_)
      · exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hS hn).1))
          ball_subset_closedBall
      · exact Icc_mem_nhds (hS hn).2.2.2.1 (hS hn).2.2.2.2
    have hcomp : ContinuousWithinAt (fun p : E × ℝ => α n (p.1, p.2 - f p.1)) D (x, s) :=
      ContinuousAt.comp_continuousWithinAt (f := fun p : E × ℝ => (p.1, p.2 - f p.1))
        (x := (x, s)) hαc (continuousWithinAt_fst.prodMk (continuousWithinAt_snd.sub hfc))
    refine hcomp.congr_of_eventuallyEq ?_ (hG hx hbx hbs hn)
    filter_upwards [self_mem_nhdsWithin, hSc.eventually_lt continuousWithinAt_const hn]
      with p hp hpn
    exact hG hp.1 hp.2.1 hp.2.2 hpn

omit [FiniteDimensional ℝ E] in
/-- By compactness of the level `c`, the derivative is nonzero slightly below `c` too. -/
theorem room (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ f ⁻¹' Iic r)) {c : ℝ}
    (hc : ∀ x ∈ Ω, c ≤ f x → fderiv ℝ f x ≠ 0) :
    ∃ a < c, ∀ x ∈ Ω, a ≤ f x → fderiv ℝ f x ≠ 0 := by
  have hK := hproper c
  have hdc : ContinuousOn (fderiv ℝ f) (Ω ∩ f ⁻¹' Iic c) :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono inter_subset_left
  have hZ : IsCompact (Ω ∩ f ⁻¹' Iic c ∩ fderiv ℝ f ⁻¹' {0}) :=
    hK.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  rcases (Ω ∩ f ⁻¹' Iic c ∩ fderiv ℝ f ⁻¹' {0}).eq_empty_or_nonempty with he | hne
  · refine ⟨c - 1, by linarith, fun x hx _ h0 => ?_⟩
    rcases le_total c (f x) with h | h
    · exact hc x hx h h0
    · exact (he ▸ (⟨⟨hx, h⟩, h0⟩ : x ∈ Ω ∩ f ⁻¹' Iic c ∩ fderiv ℝ f ⁻¹' {0}) : x ∈ (∅ : Set E))
  · obtain ⟨z, hz, hmax⟩ := hZ.exists_isMaxOn hne
      (hf.continuousOn.mono (inter_subset_left.trans inter_subset_left))
    have hzc : f z < c := not_le.1 fun h => hc z hz.1.1 h hz.2
    refine ⟨(f z + c) / 2, by linarith, fun x hx hax h0 => ?_⟩
    rcases le_total c (f x) with h | h
    · exact hc x hx h h0
    · have : f x ≤ f z := hmax (⟨⟨hx, h⟩, h0⟩ : x ∈ Ω ∩ f ⁻¹' Iic c ∩ fderiv ℝ f ⁻¹' {0})
      linarith

/-- Above the critical levels, the region is homeomorphic to an open sublevel set. -/
theorem collar (Ω : Set E) (hΩ : IsOpen Ω) (f : E → ℝ) (hf : ContDiffOn ℝ 2 f Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ f ⁻¹' Iic r)) (c : ℝ)
    (hc : ∀ x ∈ Ω, c ≤ f x → fderiv ℝ f x ≠ 0) :
    Nonempty (Ω ≃ₜ ↥(Ω ∩ f ⁻¹' Iio c)) := by
  classical
  obtain ⟨a, hac, ha⟩ := room hΩ hf hproper hc
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := transport hΩ hf hproper hab ha
  have hd : 0 < c - b := sub_pos.2 hbc
  let σ : ℝ → ℝ := fun s => c - (c - b) ^ 2 / (c + s - 2 * b)
  let τ : ℝ → ℝ := fun t => 2 * b - c + (c - b) ^ 2 / (c - t)
  have hσb : σ b = b := by
    have : c + b - 2 * b = c - b := by ring
    simp only [σ, this]
    field_simp
    ring
  have hτb : τ b = b := by
    simp only [τ]
    field_simp
    ring
  have hσ : ∀ s, b ≤ s → b ≤ σ s ∧ σ s < c := by
    intro s hs
    have h1 : 0 < c + s - 2 * b := by linarith
    have h2 : (c - b) ^ 2 / (c + s - 2 * b) ≤ c - b := by
      rw [div_le_iff₀ h1]
      nlinarith
    have h3 : 0 < (c - b) ^ 2 / (c + s - 2 * b) := by positivity
    constructor <;> simp only [σ] <;> linarith
  have hτ : ∀ t, b ≤ t → t < c → b ≤ τ t := by
    intro t ht htc
    have h1 : 0 < c - t := by linarith
    have h2 : c - b ≤ (c - b) ^ 2 / (c - t) := by
      rw [le_div_iff₀ h1]
      nlinarith
    simp only [τ]
    linarith
  have hτσ : ∀ s, b ≤ s → τ (σ s) = s := by
    intro s hs
    have h1 : c + s - 2 * b ≠ 0 := by linarith
    have h2 : c - σ s = (c - b) ^ 2 / (c + s - 2 * b) := by simp only [σ]; ring
    simp only [τ]
    rw [h2, div_div_cancel₀ (pow_ne_zero 2 hd.ne')]
    ring
  have hστ : ∀ t, b ≤ t → t < c → σ (τ t) = t := by
    intro t ht htc
    have h2 : c + τ t - 2 * b = (c - b) ^ 2 / (c - t) := by simp only [τ]; ring
    simp only [σ]
    rw [h2, div_div_cancel₀ (pow_ne_zero 2 hd.ne')]
    ring
  -- moving level `s` to level `φ s`
  have hcont : ∀ (X : Set E), X ⊆ Ω → ∀ φ : ℝ → ℝ, φ b = b →
      (∀ x ∈ X, b ≤ f x → b ≤ φ (f x)) → (∀ x ∈ X, b ≤ f x → ContinuousAt φ (f x)) →
      Continuous fun x : X => if f x ≤ b then (x : E) else G x (φ (f x)) := by
    intro X hX φ hφb hφ hφc
    have hfc : Continuous fun x : X => f x := (hf.continuousOn.mono hX).domRestrict
    refine continuous_if_le hfc continuous_const continuous_subtype_val.continuousOn ?_ ?_
    · refine hG4.comp (f := fun x : X => ((x : E), φ (f x))) ?_
        (fun x hx => ⟨hX x.2, hx, hφ x x.2 hx⟩)
      refine continuous_subtype_val.continuousOn.prodMk fun x hx => ?_
      exact ((hφc x x.2 hx).comp (f := fun x : X => f x) hfc.continuousAt).continuousWithinAt
    · intro x hx
      rw [hx, hφb]
      have := hG2 x (hX x.2) hx.ge
      rw [hx] at this
      exact this.symm
  let h : E → E := fun x => if f x ≤ b then x else G x (σ (f x))
  let k : E → E := fun y => if f y ≤ b then y else G y (τ (f y))
  have hh : ∀ x ∈ Ω, h x ∈ Ω ∩ f ⁻¹' Iio c := by
    intro x hx
    by_cases hb : f x ≤ b
    · simp only [h, if_pos hb]
      exact ⟨hx, hb.trans_lt hbc⟩
    · have hb' := (not_le.1 hb).le
      have := hG1 x hx hb' _ (hσ _ hb').1
      simp only [h, if_neg hb]
      exact ⟨this.1, by rw [mem_preimage, this.2]; exact (hσ _ hb').2⟩
  have hk : ∀ y ∈ Ω ∩ f ⁻¹' Iio c, k y ∈ Ω := by
    intro y hy
    by_cases hb : f y ≤ b
    · simp only [k, if_pos hb]
      exact hy.1
    · have hb' := (not_le.1 hb).le
      simp only [k, if_neg hb]
      exact (hG1 y hy.1 hb' _ (hτ _ hb' hy.2)).1
  -- strictness of the level maps above `b`
  have hσ' : ∀ s, b < s → b < σ s := fun s hs => lt_of_le_of_ne (hσ s hs.le).1 fun he => by
    have := hτσ s hs.le
    rw [← he, hτb] at this
    exact hs.ne this
  have hτ' : ∀ t, b < t → t < c → b < τ t := fun t ht htc =>
    lt_of_le_of_ne (hτ t ht.le htc) fun he => by
      have := hστ t ht.le htc
      rw [← he, hσb] at this
      exact ht.ne this
  have hkh : ∀ x ∈ Ω, k (h x) = x := by
    intro x hx
    by_cases hb : f x ≤ b
    · simp only [k, h, if_pos hb]
    · have hb1 := not_le.1 hb
      have hy := hG1 x hx hb1.le _ (hσ _ hb1.le).1
      have hhx : h x = G x (σ (f x)) := if_neg hb
      have hkx : k (G x (σ (f x))) = G (G x (σ (f x))) (τ (f (G x (σ (f x))))) :=
        if_neg (by rw [hy.2]; exact not_le.2 (hσ' _ hb1))
      rw [hhx, hkx, hy.2, hτσ _ hb1.le, hG3 x hx hb1.le _ (hσ _ hb1.le).1 _ hb1.le,
        hG2 x hx hb1.le]
  have hhk : ∀ y ∈ Ω ∩ f ⁻¹' Iio c, h (k y) = y := by
    intro y hy
    by_cases hb : f y ≤ b
    · simp only [k, h, if_pos hb]
    · have hb1 := not_le.1 hb
      have hz := hG1 y hy.1 hb1.le _ (hτ _ hb1.le hy.2)
      have hky : k y = G y (τ (f y)) := if_neg hb
      have hhy : h (G y (τ (f y))) = G (G y (τ (f y))) (σ (f (G y (τ (f y))))) :=
        if_neg (by rw [hz.2]; exact not_le.2 (hτ' _ hb1 hy.2))
      rw [hky, hhy, hz.2, hστ _ hb1.le hy.2, hG3 y hy.1 hb1.le _ (hτ _ hb1.le hy.2) _ hb1.le,
        hG2 y hy.1 hb1.le]
  have hhc : Continuous fun x : Ω => h x :=
    hcont Ω Subset.rfl σ hσb (fun x _ hb => (hσ _ hb).1) fun x _ hb => by
      have h1 : c + f x - 2 * b ≠ 0 := by linarith
      exact continuousAt_const.sub (continuousAt_const.div (by fun_prop) h1)
  have hkc : Continuous fun y : ↥(Ω ∩ f ⁻¹' Iio c) => k y :=
    hcont _ inter_subset_left τ hτb (fun y hy hb => hτ _ hb hy.2) fun y hy _ => by
      have h1 : c - f y ≠ 0 := (sub_pos.2 hy.2).ne'
      exact continuousAt_const.add (continuousAt_const.div (by fun_prop) h1)
  exact ⟨{
    toFun := fun x => ⟨h x, hh x x.2⟩
    invFun := fun y => ⟨k y, hk y y.2⟩
    left_inv := fun x => Subtype.ext (hkh x x.2)
    right_inv := fun y => Subtype.ext (hhk y y.2)
    continuous_toFun := hhc.subtype_mk _
    continuous_invFun := hkc.subtype_mk _ }⟩

end H2

namespace H3

open Set Metric Topology Filter

section radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma radial (φ : ℝ → ℝ) (hc : Continuous φ) (hm : StrictMono φ) (h0 : φ 0 = 0) :
    ∃ h : E → E, IsOpenEmbedding h ∧ (∀ x, φ ‖x‖ = ‖x‖ → h x = x) ∧ (∀ x, ‖h x‖ = φ ‖x‖) ∧
      (∀ y t, 0 ≤ t → ‖y‖ ≤ φ t → ∃ x, h x = y ∧ ‖x‖ ≤ t) := by
  have hpos : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => h0 ▸ hm.monotone ht
  set h : E → E := fun x => (φ ‖x‖ / ‖x‖) • x with hh
  have hn : ∀ x, ‖h x‖ = φ ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hh, h0]
    · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      simp only [hh, norm_smul, norm_div, norm_norm]
      rw [div_mul_cancel₀ _ this, Real.norm_of_nonneg (hpos _ (norm_nonneg _))]
  have hcont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h00 : h 0 = 0 := by simp [hh]
      rw [ContinuousAt, h00, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      have : Tendsto (fun x : E => φ ‖x‖) (𝓝 0) (𝓝 (φ ‖(0:E)‖)) :=
        (hc.comp continuous_norm).tendsto 0
      simpa [h0] using this
    · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      exact (((hc.comp continuous_norm).continuousAt).div
        continuous_norm.continuousAt this).smul continuousAt_id
  have hinj : Function.Injective h := by
    intro x y hxy
    have h1 : φ ‖x‖ = φ ‖y‖ := by rw [← hn, ← hn, hxy]
    have h2 : ‖x‖ = ‖y‖ := hm.injective h1
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero] at h2; exact (norm_eq_zero.1 h2.symm).symm
    · have h3 : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h4 : 0 < φ ‖x‖ := h0 ▸ hm h3
      have h5 : (φ ‖x‖ / ‖x‖) • x = (φ ‖x‖ / ‖x‖) • y := by
        have := hxy
        simp only [hh] at this
        rwa [← h2] at this
      exact smul_right_injective E (div_pos h4 h3).ne' h5
  have hsur : ∀ y t, 0 ≤ t → ‖y‖ ≤ φ t → ∃ x, h x = y ∧ ‖x‖ ≤ t := by
    intro y t ht hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by simp [hh], by simpa using ht⟩
    have h3 : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc ht hc.continuousOn
      (show ‖y‖ ∈ Icc (φ 0) (φ t) from ⟨by rw [h0]; exact h3.le, hy⟩)
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, h0] at hsy; exact absurd hsy h3.ne
      · exact h
    have hnx : ‖(s / ‖y‖) • y‖ = s := by
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h3.ne', Real.norm_of_nonneg hs0.le]
    refine ⟨(s / ‖y‖) • y, ?_, hnx.trans_le hs.2⟩
    simp only [hh, hnx, hsy, smul_smul]
    rw [div_mul_div_cancel₀ hs0.ne', div_self h3.ne', one_smul]
  refine ⟨h, ?_, ?_, hn, hsur⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    set R := ‖x‖ + 1
    have hRx : ‖x‖ < R := lt_add_one _
    have hR0 : 0 ≤ R := by positivity
    have hcl : IsClosed (h '' (closedBall 0 R \ U)) :=
      (((isCompact_closedBall (0:E) R).diff hU).image hcont).isClosed
    have hop : IsOpen (ball (0:E) (φ R) \ h '' (closedBall 0 R \ U)) := isOpen_ball.sdiff hcl
    refine mem_of_superset (hop.mem_nhds ⟨?_, ?_⟩) ?_
    · rw [mem_ball_zero_iff, hn]; exact hm hRx
    · rintro ⟨z, hz, hzx⟩
      exact hz.2 (hinj hzx ▸ hx)
    · rintro y ⟨hy1, hy2⟩
      rw [mem_ball_zero_iff] at hy1
      obtain ⟨z, rfl, hz⟩ := hsur y R hR0 hy1.le
      refine ⟨z, ?_, rfl⟩
      by_contra hzU
      exact hy2 ⟨z, ⟨by simpa using hz, hzU⟩, rfl⟩
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hh]
    · simp only [hh, hx, div_self (norm_ne_zero_iff.2 hx0), one_smul]

lemma contract (c : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E → E, IsOpenEmbedding h ∧ (∀ x, dist x c ≤ δ / 2 → h x = x) ∧
      ∀ x, dist (h x) c < δ := by
  obtain ⟨m, hmdef⟩ : ∃ m, m = δ / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hmdef]; positivity
  rw [← hmdef]
  set φ : ℝ → ℝ := fun t => min t m + m - m ^ 2 / max t m with hφ
  have h1 : ∀ t, t ≤ m → φ t = t := by
    intro t ht
    have : m ^ 2 / m = m := by field_simp
    simp only [hφ, min_eq_left ht, max_eq_right ht, this]
    ring
  have h2 : ∀ t, m ≤ t → φ t = 2 * m - m ^ 2 / t := by
    intro t ht
    simp only [hφ, min_eq_right ht, max_eq_left ht]
    ring
  have hc : Continuous φ := by
    refine ((continuous_id.min continuous_const).add continuous_const).sub
      (continuous_const.div (continuous_id.max continuous_const) ?_)
    intro t
    exact (lt_of_lt_of_le hm0 (le_max_right _ _)).ne'
  have hmono : StrictMono φ := by
    have a : StrictMonoOn φ (Iic m) := fun x hx y hy hxy => by
      rw [h1 x hx, h1 y hy]; exact hxy
    have b : StrictMonoOn φ (Ici m) := fun x hx y hy hxy => by
      rw [h2 x hx, h2 y hy]
      have : m ^ 2 / y < m ^ 2 / x :=
        div_lt_div_of_pos_left (by positivity) (lt_of_lt_of_le hm0 hx) hxy
      linarith
    exact StrictMonoOn.Iic_union_Ici a b
  have h0 : φ 0 = 0 := h1 0 hm0.le
  have hlt : ∀ t, φ t < δ := by
    intro t
    rcases le_total t m with h | h
    · rw [h1 t h]; linarith
    · rw [h2 t h]
      have : 0 < m^2/t := div_pos (by positivity) (lt_of_lt_of_le hm0 h)
      linarith
  obtain ⟨g, hg, hid, hn, -⟩ := radial (E := E) φ hc hmono h0
  refine ⟨fun x => g (x - c) + c, ?_, ?_, ?_⟩
  · exact (Homeomorph.addRight c).isOpenEmbedding.comp
      (hg.comp (Homeomorph.subRight c).isOpenEmbedding)
  · intro x hx
    rw [dist_eq_norm] at hx
    show g (x - c) + c = x
    rw [hid _ (h1 _ hx), sub_add_cancel]
  · intro x
    simp only [dist_eq_norm, add_sub_cancel_right, hn]
    exact hlt _

lemma expand (c : E) {δ δ' : ℝ} (hδ : 0 < δ) (h' : δ < δ') (R : ℝ) :
    ∃ h : E → E, IsOpenEmbedding h ∧ (∀ x, dist x c ≤ δ → h x = x) ∧
      ∀ y, dist y c ≤ R → ∃ x, dist x c < δ' ∧ h x = y := by
  obtain ⟨m, hm⟩ : ∃ m, m = (δ + δ') / 2 := ⟨_, rfl⟩
  have hm1 : δ < m := by linarith
  have hm2 : m < δ' := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = |R| / (m - δ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact div_nonneg (abs_nonneg _) (by linarith)
  set φ : ℝ → ℝ := fun t => t + M * max (t - δ) 0 with hφ
  have h1 : ∀ t, t ≤ δ → φ t = t := by
    intro t ht
    simp only [hφ, max_eq_right (sub_nonpos.2 ht)]
    ring
  have hc : Continuous φ := by fun_prop
  have hmono : StrictMono φ := by
    intro x y hxy
    have : max (x - δ) 0 ≤ max (y - δ) 0 := max_le_max (by linarith) le_rfl
    have := mul_le_mul_of_nonneg_left this hM0
    simp only [hφ]
    linarith
  have h2 : R ≤ φ m := by
    have h3 : (m - δ) ≠ 0 := by linarith
    simp only [hφ, max_eq_left (sub_nonneg.2 hm1.le), hM, div_mul_cancel₀ _ h3]
    linarith [le_abs_self R]
  obtain ⟨g, hg, hid, hn, hs⟩ := radial (E := E) φ hc hmono (h1 0 hδ.le)
  refine ⟨fun x => g (x - c) + c, ?_, ?_, ?_⟩
  · exact (Homeomorph.addRight c).isOpenEmbedding.comp
      (hg.comp (Homeomorph.subRight c).isOpenEmbedding)
  · intro x hx
    rw [dist_eq_norm] at hx
    show g (x - c) + c = x
    rw [hid _ (h1 _ hx), sub_add_cancel]
  · intro y hy
    rw [dist_eq_norm] at hy
    obtain ⟨x, hx, hxm⟩ := hs (y - c) m (by linarith) (hy.trans h2)
    exact ⟨x + c, by simpa [dist_eq_norm] using hxm.trans_lt hm2, by simp [hx]⟩

lemma squeeze {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ s : E ≃ₜ E, (∀ x, r + 1 ≤ ‖x‖ → s x = x) ∧ ∀ x, ‖x‖ ≤ r → ‖s x‖ ≤ ε := by
  have hr1 : 0 < r + 1 := by linarith
  set φ : ℝ → ℝ := fun t => max t (min ((r + 1) / ε * t) (r + t / (r + 1))) with hφ
  have hc : Continuous φ := by fun_prop
  have hmono : StrictMono φ := by
    intro x y hxy
    have h3 := mul_lt_mul_of_pos_left hxy (div_pos hr1 hε)
    have h4 := div_lt_div_of_pos_right hxy hr1
    exact max_lt_max hxy (min_lt_min h3 (by linarith))
  have h0 : φ 0 = 0 := by simp [hφ, hr]
  have h1 : ∀ t, r + 1 ≤ t → φ t = t := by
    intro t ht
    refine max_eq_left ((min_le_right _ _).trans ?_)
    have : t / (r + 1) ≤ t - r := by
      rw [div_le_iff₀ hr1]
      nlinarith
    linarith
  have h2 : r ≤ φ ε := by
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · rw [div_mul_cancel₀ _ hε.ne']; linarith
    · have := div_pos hε hr1
      linarith
  obtain ⟨g, hg, hid, hn, hs⟩ := radial (E := E) φ hc hmono h0
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨x, hx, -⟩ := hs y ‖y‖ (norm_nonneg _) (le_max_left _ _)
    exact ⟨x, hx⟩
  refine ⟨(hg.toHomeomorphOfSurjective hsurj).symm, ?_, ?_⟩
  · intro x hx
    rw [Homeomorph.symm_apply_eq]
    exact (hid x (h1 _ hx)).symm
  · intro x hx
    obtain ⟨z, rfl⟩ := hsurj x
    have : (hg.toHomeomorphOfSurjective hsurj).symm (g z) = z :=
      (hg.toHomeomorphOfSurjective hsurj).symm_apply_apply z
    rw [this]
    rw [hn] at hx
    exact hmono.le_iff_le.1 (hx.trans h2)

end radial

lemma extendHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {j : X → Y} (hj : IsOpenEmbedding j) (σ : X ≃ₜ X) {C : Set X} (hC : IsCompact C)
    (hσ : ∀ x, x ∉ C → σ x = x) : ∃ Θ : Y ≃ₜ Y, ∀ x, Θ (j x) = j (σ x) := by
  have key : ∀ τ : X ≃ₜ X, (∀ x, x ∉ C → τ x = x) →
      Continuous (Function.extend j (j ∘ τ) id) := by
    intro τ hτ
    have ha : ∀ x, Function.extend j (j ∘ τ) id (j x) = j (τ x) := fun x =>
      hj.injective.extend_apply _ _ x
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      rw [← hj.continuousAt_iff]
      have : Function.extend j (j ∘ τ) id ∘ j = j ∘ τ := funext ha
      rw [this]
      exact (hj.continuous.comp τ.continuous).continuousAt
    · have hop : IsOpen (j '' C)ᶜ := (hC.image hj.continuous).isClosed.isOpen_compl
      have hyC : y ∈ (j '' C)ᶜ := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
      refine continuousAt_id.congr ?_
      filter_upwards [hop.mem_nhds hyC] with z hz
      by_cases hzr : ∃ x, j x = z
      · obtain ⟨x, rfl⟩ := hzr
        rw [ha, hτ x (fun h => hz ⟨x, h, rfl⟩), id]
      · rw [Function.extend_apply' _ _ _ hzr]
  have hσ' : ∀ x, x ∉ C → σ.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hσ x hx]
  have inv : ∀ τ τ' : X ≃ₜ X, (∀ x, τ' (τ x) = x) → ∀ y,
      Function.extend j (j ∘ τ') id (Function.extend j (j ∘ τ) id y) = y := by
    intro τ τ' h y
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [hj.injective.extend_apply, Function.comp_apply, hj.injective.extend_apply,
        Function.comp_apply, h]
    · rw [Function.extend_apply' _ _ _ hy, id, Function.extend_apply' _ _ _ hy, id]
  exact ⟨⟨⟨Function.extend j (j ∘ σ) id, Function.extend j (j ∘ σ.symm) id,
    inv σ σ.symm σ.symm_apply_apply, inv σ.symm σ σ.apply_symm_apply⟩, key σ hσ, key _ hσ'⟩,
    fun x => hj.injective.extend_apply _ _ x⟩

section cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma extend_step {j : E → E} (hj : IsOpenEmbedding j) {r : ℝ} (hr : 0 ≤ r) {K : Set E}
    (hK : IsCompact K) : ∃ j' : E → E, IsOpenEmbedding j' ∧ (∀ x, ‖x‖ ≤ r → j' x = j x) ∧
      ∀ k ∈ K, ∃ x, ‖x‖ < r + 1 ∧ j' x = k := by
  have h1 : j '' ball 0 (r + 1) ∈ 𝓝 (j 0) :=
    (hj.isOpenMap _ isOpen_ball).mem_nhds ⟨0, by simp; linarith, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨ε, hε, hsub2⟩ := Metric.continuousAt_iff.1
    (hj.continuous.continuousAt (x := 0)) (δ / 2) (half_pos hδ)
  obtain ⟨s, hs1, hs2⟩ := squeeze (E := E) hr (half_pos hε)
  obtain ⟨Θ, hΘ⟩ := extendHomeo hj s.symm (isCompact_closedBall (0 : E) (r + 1)) (by
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [Homeomorph.symm_apply_eq, hs1 x hx.le])
  obtain ⟨R, hR⟩ := (hK.image Θ.symm.continuous).isBounded.subset_closedBall (j 0)
  obtain ⟨g, hg, hg1, hg2⟩ := expand (j 0) (half_pos hδ) (half_lt_self hδ) R
  refine ⟨fun x => Θ (g (j (s x))),
    Θ.isOpenEmbedding.comp (hg.comp (hj.comp s.isOpenEmbedding)), ?_, ?_⟩
  · intro x hx
    have h2 : dist (j (s x)) (j 0) < δ / 2 := hsub2 (by
      rw [dist_zero_right]; linarith [hs2 x hx])
    show Θ (g (j (s x))) = j x
    rw [hg1 _ h2.le, hΘ, s.symm_apply_apply]
  · intro k hk
    obtain ⟨y, hy, hgy⟩ := hg2 (Θ.symm k) (hR ⟨k, hk, rfl⟩)
    obtain ⟨z, hz, rfl⟩ := hsub hy
    refine ⟨s.symm z, ?_, ?_⟩
    · by_contra hcon
      rw [not_lt] at hcon
      have h3 := hs1 _ hcon
      rw [s.apply_symm_apply] at h3
      rw [← h3] at hcon
      rw [mem_ball_zero_iff] at hz
      linarith
    · show Θ (g (j (s (s.symm z)))) = k
      rw [s.apply_symm_apply, hgy, Θ.apply_symm_apply]

lemma mono_step {M : Type*} [TopologicalSpace M] [T2Space M]
    (H : ∀ C : Set M, IsCompact C → ∃ u : E → M, IsOpenEmbedding u ∧ C ⊆ range u)
    {f : E → M} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 ≤ r) {C : Set M} (hC : IsCompact C) :
    ∃ f' : E → M, IsOpenEmbedding f' ∧ (∀ x, ‖x‖ ≤ r → f' x = f x) ∧
      ∀ k ∈ C, ∃ x, ‖x‖ < r + 1 ∧ f' x = k := by
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := contract (0 : E) (δ := 2 * (r + 1)) (by linarith)
  obtain ⟨u, hu, hCu⟩ := H (f '' closedBall 0 (2 * (r + 1)) ∪ C)
    (((isCompact_closedBall _ _).image hf.continuous).union hC)
  have h1 : ∀ x, ∃ y, u y = f (κ x) := fun x =>
    hCu (Or.inl ⟨κ x, mem_closedBall.2 (hκ2 x).le, rfl⟩)
  choose j hj using h1
  have h2 : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_comp j hu ?_
    have : u ∘ j = f ∘ κ := funext hj
    rw [this]
    exact hf.comp hκ
  have h3 : IsCompact (u ⁻¹' C) :=
    hu.isInducing.isCompact_preimage' hC (subset_union_right.trans hCu)
  obtain ⟨j', hj', hj1, hj2⟩ := extend_step h2 hr h3
  refine ⟨u ∘ j', hu.comp hj', ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, hj1 x hx, hj, hκ1 x (by rw [dist_zero_right]; linarith)]
  · intro k hk
    obtain ⟨y, rfl⟩ := hCu (Or.inr hk)
    obtain ⟨x, hx, hxy⟩ := hj2 y hk
    exact ⟨x, hx, congrArg u hxy⟩

theorem homeo_of_cells {M : Type*} [TopologicalSpace M] [T2Space M] (K : ℕ → Set M)
    (hK : ∀ n, IsCompact (K n)) (hcov : ∀ x, ∃ n, x ∈ K n)
    (H : ∀ C : Set M, IsCompact C → ∃ u : E → M, IsOpenEmbedding u ∧ C ⊆ range u) :
    Nonempty (E ≃ₜ M) := by
  have step : ∀ (f : {f : E → M // IsOpenEmbedding f}) (n : ℕ),
      ∃ f' : {f : E → M // IsOpenEmbedding f}, (∀ x, ‖x‖ ≤ n → f'.1 x = f.1 x) ∧
        ∀ k ∈ K n, ∃ x, ‖x‖ < n + 1 ∧ f'.1 x = k := by
    intro f n
    obtain ⟨f', h1, h2, h3⟩ := mono_step H f.2 (Nat.cast_nonneg n) (hK n)
    exact ⟨⟨f', h1⟩, h2, h3⟩
  choose st hst1 hst2 using step
  obtain ⟨u0, hu0, -⟩ := H ∅ isCompact_empty
  let f : ℕ → {f : E → M // IsOpenEmbedding f} :=
    fun n => Nat.rec ⟨u0, hu0⟩ (fun n g => st g n) n
  have hf : ∀ n, f (n + 1) = st (f n) n := fun n => rfl
  have hag : ∀ n m : ℕ, n ≤ m → ∀ x, ‖x‖ ≤ n → (f m).1 x = (f n).1 x := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro x _; rfl
    | succ m hnm ih =>
      intro x hx
      rw [hf, hst1 _ _ x (hx.trans (by exact_mod_cast hnm)), ih x hx]
  set F : E → M := fun x => (f ⌈‖x‖⌉₊).1 x with hFdef
  have hF : ∀ (n : ℕ) x, ‖x‖ ≤ n → F x = (f n).1 x := fun n x hx =>
    (hag _ n (Nat.ceil_le.2 hx) x (Nat.le_ceil _)).symm
  have hemb : IsOpenEmbedding F := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine ((f n).2.continuous.continuousAt (x := x)).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
      exact (hF n z (mem_ball_zero_iff.1 hz).le).symm
    · intro x y hxy
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
      rw [hF n x ((le_max_left _ _).trans hn.le), hF n y ((le_max_right _ _).trans hn.le)] at hxy
      exact (f n).2.injective hxy
    · intro U hU
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine mem_of_superset (((f n).2.isOpenMap _ (hU.inter isOpen_ball)).mem_nhds
        ⟨x, ⟨hx, mem_ball_zero_iff.2 hn⟩, (hF n x hn.le).symm⟩) ?_
      rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
      exact ⟨z, hz, hF n z (mem_ball_zero_iff.1 hzn).le⟩
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨n, hn⟩ := hcov y
    obtain ⟨x, hx, hxy⟩ := hst2 (f n) n y hn
    refine ⟨x, ?_⟩
    rw [hF (n + 1) x (by push_cast; exact hx.le), hf]
    exact hxy
  exact ⟨hemb.toHomeomorphOfSurjective hsur⟩

end cells

lemma lift_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {F : X → Y} (hF : Continuous F) {h : Y → Y} (hh : IsOpenEmbedding h) {y0 : Y} {N : Set Y}
    (hN : IsOpen N) (h0 : y0 ∈ N) (hid : ∀ y ∈ N, h y = y) (hr : ∀ x, ∃ x', F x' = h (F x))
    (hinj : ∀ x x', F x = F x' → F x ∈ range h → F x ≠ y0 → x = x')
    (hop : ∀ V : Set X, IsOpen V → (∀ x ∈ V, F x ∈ range h ∧ F x ≠ y0) → IsOpen (F '' V)) :
    ∃ ψ : X → X, Continuous ψ ∧ (∀ x, F (ψ x) = h (F x)) ∧ (∀ x, F x ∈ N → ψ x = x) ∧
      (∀ x x', F x' = h (F x) → F x ≠ y0 → x' = ψ x) ∧
      (∀ V : Set X, IsOpen V → (∀ U : Set X, U ⊆ V → IsOpen U → (∀ x ∈ U, F x ≠ y0) →
        IsOpen (F '' U)) → IsOpen (ψ '' V)) := by
  have ex : ∀ x, ∃ x', F x' = h (F x) ∧ (F x ∈ N → x' = x) := by
    intro x
    by_cases hx : F x ∈ N
    · exact ⟨x, (hid _ hx).symm, fun _ => rfl⟩
    · obtain ⟨x', hx'⟩ := hr x
      exact ⟨x', hx', fun h => absurd h hx⟩
  choose ψ h1 h2 using ex
  have hne : ∀ x, F x ≠ y0 → h (F x) ≠ y0 := by
    intro x hx hcon
    rw [← hid y0 h0] at hcon
    exact hx (hh.injective hcon)
  have h3 : ∀ x x', F x' = h (F x) → F x ≠ y0 → x' = ψ x := by
    intro x x' hx' hx
    exact hinj x' (ψ x) (hx'.trans (h1 x).symm) ⟨F x, hx'.symm⟩ (hx' ▸ hne x hx)
  refine ⟨ψ, ?_, h1, h2, h3, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : F x ∈ N
    · refine continuousAt_id.congr ?_
      filter_upwards [(hN.preimage hF).mem_nhds hx] with z hz
      exact (h2 z hz).symm
    · have hx0 : F x ≠ y0 := fun h => hx (h ▸ h0)
      intro V hV
      obtain ⟨V', hsub, hopen, hmem⟩ := mem_nhds_iff.1 hV
      have hV2 : IsOpen (V' ∩ F ⁻¹' (range h ∩ {y0}ᶜ)) :=
        hopen.inter ((hh.isOpen_range.inter isOpen_compl_singleton).preimage hF)
      have hV3 := hop _ hV2 (fun z hz => ⟨hz.2.1, hz.2.2⟩)
      have hV4 : (h ∘ F) ⁻¹' (F '' (V' ∩ F ⁻¹' (range h ∩ {y0}ᶜ))) ∈ 𝓝 x := by
        refine (hV3.preimage (hh.continuous.comp hF)).mem_nhds ⟨ψ x, ⟨hmem, ?_, ?_⟩, h1 x⟩
        · rw [h1]; exact mem_range_self _
        · rw [h1]; exact hne x hx0
      rw [Filter.mem_map]
      filter_upwards [hV4] with z hz
      obtain ⟨v, hv, hvz⟩ := hz
      have : v = ψ z := hinj v (ψ z) (hvz.trans (h1 z).symm) hv.2.1 hv.2.2
      exact hsub (this ▸ hv.1)
  · suffices hsuff : ∀ V : Set X, (∀ x ∈ V, F x ≠ y0) → IsOpen (F '' V) → IsOpen (ψ '' V) by
      intro V hV hU
      have hsplit : ψ '' V = (V ∩ F ⁻¹' N) ∪ ψ '' (V ∩ F ⁻¹' {y0}ᶜ) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hxN : F x ∈ N
          · left
            rw [h2 x hxN]
            exact ⟨hx, hxN⟩
          · exact Or.inr ⟨x, ⟨hx, fun h => hxN (h ▸ h0)⟩, rfl⟩
        · rintro (⟨hz, hzN⟩ | ⟨x, hx, rfl⟩)
          · exact ⟨z, hz, h2 z hzN⟩
          · exact ⟨x, hx.1, rfl⟩
      rw [hsplit]
      have hV2 : IsOpen (V ∩ F ⁻¹' {y0}ᶜ) := hV.inter (isOpen_compl_singleton.preimage hF)
      exact (hV.inter (hN.preimage hF)).union
        (hsuff _ (fun x hx => hx.2) (hU _ inter_subset_left hV2 fun x hx => hx.2))
    intro V hVy hFV
    have : ψ '' V = F ⁻¹' (h '' (F '' V)) := by
      ext x'
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨F x, ⟨x, hx, rfl⟩, (h1 x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxx⟩
        exact ⟨x, hx, (h3 x x' hxx.symm (hVy x hx)).symm⟩
    rw [this]
    exact (hh.isOpenMap _ hFV).preimage hF

lemma lift_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {F : X → Y} (hF : Continuous F) {h : Y → Y} (hh : IsOpenEmbedding h) {y0 : Y} {N : Set Y}
    (hN : IsOpen N) (h0 : y0 ∈ N) (hid : ∀ y ∈ N, h y = y) (hr : ∀ x, ∃ x', F x' = h (F x))
    (hinj : ∀ x x', F x = F x' → F x ≠ y0 → x = x')
    (hop : ∀ V : Set X, IsOpen V → (∀ x ∈ V, F x ≠ y0) → IsOpen (F '' V)) :
    ∃ ψ : X → X, IsOpenEmbedding ψ ∧ (∀ x, F (ψ x) = h (F x)) ∧ (∀ x, F x ∈ N → ψ x = x) ∧
      (∀ x x', F x' = h (F x) → F x ≠ y0 → x' = ψ x) := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := lift_exists hF hh hN h0 hid hr
    (fun x x' a _ b => hinj x x' a b) (fun V hV hy => hop V hV fun x hx => (hy x hx).2)
  refine ⟨ψ, IsOpenEmbedding.of_continuous_injective_isOpenMap h1 ?_ ?_, h2, h3, h4⟩
  · intro x x' hxx
    have h6 : F x = F x' := hh.injective (by rw [← h2, ← h2, hxx])
    by_cases hx : F x ∈ N
    · rw [← h3 x hx, hxx, h3 x' (h6 ▸ hx)]
    · exact hinj x x' h6 (fun h => hx (h ▸ h0))
  · intro V hV
    exact h5 V hV fun U _ hU hUy => hop U hU hUy

lemma image_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : X → Y}
    (hcl : IsClosedMap F) (hs : Function.Surjective F) {P : Y → Prop}
    (hinj : ∀ x x', F x = F x' → P (F x) → x = x') {V : Set X} (hV : IsOpen V)
    (hVP : ∀ x ∈ V, P (F x)) : IsOpen (F '' V) := by
  have : F '' V = (F '' Vᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      exact hx' (hinj x x' he.symm (hVP x hx) ▸ hx)
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      by_contra h
      exact hy ⟨x, fun hxV => h ⟨x, hxV, rfl⟩, rfl⟩
  rw [this]
  exact (hcl _ hV.isClosed_compl).isOpen_compl

section main
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem homeo_of_cell {W : Type*} [TopologicalSpace W] [T2Space W] {p : W → E}
    (hp : IsProperMap p) (hs : Function.Surjective p)
    (hinj : ∀ x y, p x = p y → p x ≠ 0 → x = y) {u : E → W} (hu : IsOpenEmbedding u)
    (hAu : ∀ x, p x = 0 → x ∈ range u) : Nonempty (E ≃ₜ W) := by
  refine homeo_of_cells (fun n : ℕ => p ⁻¹' closedBall 0 n)
    (fun n => hp.isCompact_preimage (isCompact_closedBall _ _))
    (fun x => ?_) (fun C hC => ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge ‖p x‖
    exact ⟨n, by simpa using hn⟩
  · have hop : IsOpen (p '' (range u)ᶜ)ᶜ :=
      (hp.isClosedMap _ hu.isOpen_range.isClosed_compl).isOpen_compl
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hop 0 (fun ⟨x, hx, hx0⟩ => hx (hAu x hx0))
    have hin : ∀ x, dist (p x) 0 < δ → x ∈ range u := by
      intro x hx
      by_contra hcon
      exact hsub hx ⟨x, hcon, rfl⟩
    obtain ⟨R, hR⟩ := (hC.image hp.continuous).isBounded.subset_closedBall 0
    obtain ⟨h, hh, hh1, hh2⟩ := expand (0 : E) (half_pos hδ) (half_lt_self hδ) R
    obtain ⟨G, hG, hG1, hG2, hG3⟩ := lift_embedding hp.continuous hh (y0 := 0)
      (N := ball 0 (δ / 2)) isOpen_ball (mem_ball_self (half_pos hδ))
      (fun y hy => hh1 y (mem_ball.1 hy).le) (fun x => hs _) hinj
      (fun V hV hVy => image_open hp.isClosedMap hs (P := (· ≠ 0)) hinj hV hVy)
    refine ⟨G ∘ u, hG.comp hu, ?_⟩
    intro k hk
    obtain ⟨y, hy, hyk⟩ := hh2 (p k) (hR ⟨k, hk, rfl⟩)
    obtain ⟨x, rfl⟩ := hs y
    by_cases hx0 : p x = 0
    · have hk0 : p k = 0 := by
        rw [← hyk, hx0]
        exact hh1 0 (by simp; linarith)
      obtain ⟨e, he⟩ := hAu k hk0
      refine ⟨e, ?_⟩
      rw [Function.comp_apply, he]
      exact hG2 k (by rw [hk0]; exact mem_ball_self (half_pos hδ))
    · obtain ⟨e, he⟩ := hin x hy
      refine ⟨e, ?_⟩
      rw [Function.comp_apply, he]
      exact (hG3 x k hyk.symm hx0).symm

theorem cellular {F : E → E} (hF : Continuous F) (hcl : IsClosedMap F)
    (hs : Function.Surjective F) {a b : E} (hab : a ≠ b)
    (hinj : ∀ x x', F x = F x' → F x ≠ a → F x ≠ b → x = x') {V : Set E} (hV : IsOpen V)
    (hAV : ∀ x, F x = a → x ∈ V) :
    ∃ χ : E → E, IsOpenEmbedding χ ∧ (∀ x, F x = a → x ∈ range χ) ∧ range χ ⊆ V := by
  have hd : 0 < dist a b := dist_pos.2 hab
  obtain ⟨h, hh, hh1, hh2⟩ := contract b hd
  have hbN : b ∈ ball b (dist a b / 2) := mem_ball_self (half_pos hd)
  have hhN : ∀ y ∈ ball b (dist a b / 2), h y = y := fun y hy => hh1 y (mem_ball.1 hy).le
  have har : a ∉ range h := fun ⟨x, hx⟩ => (hx ▸ hh2 x).false
  have hinj1 : ∀ x x', F x = F x' → (F x ∈ range h ∧ F x ≠ b) → x = x' := fun x x' h1 h2 =>
    hinj x x' h1 (fun h => har (h ▸ h2.1)) h2.2
  obtain ⟨ψ, c1, c2, c3, c4, c5⟩ := lift_exists hF hh (y0 := b) isOpen_ball hbN hhN
    (fun x => hs _) (fun x x' h1 h2 h3 => hinj1 x x' h1 ⟨h2, h3⟩)
    (fun V hV hVy => image_open hcl hs (P := fun y => y ∈ range h ∧ y ≠ b) hinj1 hV hVy)
  obtain ⟨xa, hxa⟩ := hs a
  have hfib : ∀ x, F x = a → ψ x = ψ xa := fun x hx =>
    c4 xa (ψ x) (by rw [c2, hx, hxa]) (by rw [hxa]; exact hab)
  have hfib' : ∀ x, ψ x = ψ xa → F x = a := by
    intro x hx
    rw [← hxa]
    exact hh.injective (by rw [← c2, ← c2, hx])
  have hψinj : ∀ x x', ψ x = ψ x' → ψ x ≠ ψ xa → x = x' := by
    intro x x' hxx hx
    have h1 : F x = F x' := hh.injective (by rw [← c2, ← c2, hxx])
    by_cases hxN : F x ∈ ball b (dist a b / 2)
    · rw [← c3 x hxN, hxx, c3 x' (h1 ▸ hxN)]
    · exact hinj x x' h1 (fun h => hx (hfib x h)) (fun h => hxN (h ▸ hbN))
  have hψopen : ∀ V : Set E, IsOpen V → (∀ x ∈ V, ψ x ≠ ψ xa) → IsOpen (ψ '' V) := by
    intro V hV hVy
    refine c5 V hV fun U hUV hU hUb => ?_
    exact image_open hcl hs (P := fun y => y ≠ a ∧ y ≠ b)
      (fun x x' h1 h2 => hinj x x' h1 h2.1 h2.2) hU
      (fun x hx => ⟨fun h => hVy x (hUV hx) (hfib x h), hUb x hx⟩)
  have hM : IsOpen (F '' Vᶜ)ᶜ := (hcl _ hV.isClosed_compl).isOpen_compl
  have hO : IsOpen (F ⁻¹' (h '' (F '' Vᶜ)ᶜ)) := (hh.isOpenMap _ hM).preimage hF
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO (ψ xa)
    ⟨a, fun ⟨x, hx, hxa'⟩ => hx (hAV x hxa'), by rw [c2, hxa]⟩
  have hr : ∀ z ∈ ball (ψ xa) δ, ∃ x, ψ x = z := by
    intro z hz
    obtain ⟨m, -, hmz⟩ := hsub hz
    obtain ⟨x, rfl⟩ := hs m
    by_cases hxb : F x = b
    · refine ⟨z, c3 z ?_⟩
      rw [← hmz, hxb, hhN b hbN]
      exact hbN
    · exact ⟨x, (c4 x z hmz.symm hxb).symm⟩
  have hin : ∀ x, ψ x ∈ ball (ψ xa) δ → x ∈ V := by
    intro x hx
    obtain ⟨m, hm, hmz⟩ := hsub hx
    rw [c2] at hmz
    have hmx := hh.injective hmz
    by_contra hcon
    exact hm ⟨x, hcon, hmx.symm⟩
  obtain ⟨g, hg, hg1, hg2⟩ := contract (ψ xa) hδ
  have haN : ψ xa ∈ ball (ψ xa) (δ / 2) := mem_ball_self (half_pos hδ)
  obtain ⟨χ, d1, d2, d3, -⟩ := lift_embedding c1 hg isOpen_ball haN
    (fun y hy => hg1 y (mem_ball.1 hy).le) (fun x => hr _ (hg2 _)) hψinj hψopen
  refine ⟨χ, d1, ?_, ?_⟩
  · intro x hx
    exact ⟨x, d3 x (by rw [hfib x hx]; exact haN)⟩
  · rintro _ ⟨x, rfl⟩
    exact hin _ (by rw [d2]; exact hg2 _)

theorem two_fibres {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space X] [T2Space Y] {F₀ : X → Y} (hF : Continuous F₀) (hs : Function.Surjective F₀)
    {a b q' : Y} (hab : a ≠ b) (hqa : q' ≠ a) (hqb : q' ≠ b)
    (hinj : ∀ x x', F₀ x = F₀ x' → F₀ x ≠ a → F₀ x ≠ b → x = x')
    (hX : ∀ q : X, Nonempty (E ≃ₜ ({q}ᶜ : Set X))) (hY : Nonempty (E ≃ₜ ({q'}ᶜ : Set Y)))
    {k : E → Y} (hk : IsOpenEmbedding k) (hka : k 0 = a) (hkb : b ∉ range k) :
    Nonempty (E ≃ₜ F₀ ⁻¹' range k) := by
  have hcl : IsClosedMap F₀ := hF.isClosedMap
  obtain ⟨q, hq⟩ := hs q'
  have hq1 : ∀ x, F₀ x = q' → x = q := fun x hx =>
    hinj x q (hx.trans hq.symm) (hx ▸ hqa) (hx ▸ hqb)
  obtain ⟨eX⟩ := hX q
  obtain ⟨eY⟩ := hY
  have hi : IsOpenEmbedding (fun x => (eX x : X)) :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp eX.isOpenEmbedding
  have hj : IsOpenEmbedding (fun x => (eY x : Y)) :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp eY.isOpenEmbedding
  have hne : ∀ x, F₀ (eX x) ≠ q' := fun x hx => (eX x).2 (hq1 _ hx)
  have hisur : ∀ x, x ≠ q → ∃ e, (eX e : X) = x := fun x hx =>
    ⟨eX.symm ⟨x, hx⟩, by rw [eX.apply_symm_apply]⟩
  have hjsur : ∀ y, y ≠ q' → ∃ e, (eY e : Y) = y := fun y hy =>
    ⟨eY.symm ⟨y, hy⟩, by rw [eY.apply_symm_apply]⟩
  set F : E → E := fun x => eY.symm ⟨F₀ (eX x), hne x⟩ with hFdef
  have key : ∀ x, (eY (F x) : Y) = F₀ (eX x) := fun x => by
    rw [hFdef, eY.apply_symm_apply]
  have hFc : Continuous F := eY.symm.continuous.comp ((hF.comp hi.continuous).subtype_mk _)
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := hs (eY y)
    have hxq : x ≠ q := fun h => (eY y).2 (by rw [← hx, h, hq]; rfl)
    obtain ⟨e, rfl⟩ := hisur x hxq
    exact ⟨e, hj.injective ((key e).trans hx)⟩
  have hFcl : IsClosedMap F := by
    intro C hC
    have h1 : IsClosed ((fun x => (eX x : X)) '' Cᶜ)ᶜ :=
      (hi.isOpenMap _ hC.isOpen_compl).isClosed_compl
    have h2 : F '' C = (fun x => (eY x : Y)) ⁻¹' (F₀ '' ((fun x => (eX x : X)) '' Cᶜ)ᶜ) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨eX x, ?_, (key x).symm⟩
        rintro ⟨z, hz, hzx⟩
        exact hz (hi.injective hzx ▸ hx)
      · rintro ⟨x, hx, hxy⟩
        have hxq : x ≠ q := fun h => (eY y).2 (by
          have hxy' : F₀ x = (eY y : Y) := hxy
          rw [← hxy', h, hq]; rfl)
        obtain ⟨e, rfl⟩ := hisur x hxq
        refine ⟨e, ?_, hj.injective ((key e).trans hxy)⟩
        by_contra he
        exact hx ⟨e, he, rfl⟩
    rw [h2]
    exact (hcl _ h1).preimage hj.continuous
  obtain ⟨a₁, ha₁⟩ := hjsur a hqa.symm
  obtain ⟨b₁, hb₁⟩ := hjsur b hqb.symm
  have hFa : ∀ x, F x = a₁ ↔ F₀ (eX x) = a := fun x => by
    rw [← key, ← ha₁]; exact hj.injective.eq_iff.symm
  have hFb : ∀ x, F x = b₁ ↔ F₀ (eX x) = b := fun x => by
    rw [← key, ← hb₁]; exact hj.injective.eq_iff.symm
  have hWo : IsOpen (F₀ ⁻¹' range k) := hk.isOpen_range.preimage hF
  obtain ⟨χ, hχ, hχ1, hχ2⟩ := cellular hFc hFcl hFs (a := a₁) (b := b₁)
    (fun h => hab (by rw [← ha₁, ← hb₁, h]))
    (fun x x' h1 h2 h3 => hi.injective (hinj _ _ (by rw [← key, ← key, h1])
      (fun h => h2 ((hFa x).2 h)) (fun h => h3 ((hFb x).2 h))))
    (hWo.preimage hi.continuous)
    (fun x hx => ⟨0, hka.trans ((hFa x).1 hx).symm⟩)
  let u : E → F₀ ⁻¹' range k := fun x => ⟨eX (χ x), hχ2 (mem_range_self x)⟩
  have hu : IsOpenEmbedding u :=
    IsOpenEmbedding.of_comp u hWo.isOpenEmbedding_subtypeVal (hi.comp hχ)
  let kh : E ≃ₜ range k := hk.isEmbedding.toHomeomorph
  have hkh : ∀ x, (kh x : Y) = k x := fun x => rfl
  have hres : IsProperMap ((range k).restrictPreimage F₀) := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hF.restrictPreimage, hcl.restrictPreimage _, fun y => ?_⟩
    rw [Subtype.isCompact_iff]
    have : Subtype.val '' ((range k).restrictPreimage F₀ ⁻¹' {y}) = F₀ ⁻¹' {(y : Y)} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact congrArg Subtype.val hz
      · intro hx
        have hx' : F₀ x = y := hx
        exact ⟨⟨x, by rw [mem_preimage, hx']; exact y.2⟩, Subtype.ext hx', rfl⟩
    rw [this]
    exact (isClosed_singleton.preimage hF).isCompact
  have hp : IsProperMap (kh.symm ∘ (range k).restrictPreimage F₀) :=
    kh.symm.isProperMap.comp hres
  have hpk : ∀ x, k ((kh.symm ∘ (range k).restrictPreimage F₀) x) = F₀ x := by
    intro x
    rw [← hkh, Function.comp_apply, kh.apply_symm_apply]
    rfl
  refine homeo_of_cell hp ?_ ?_ hu ?_
  · intro y
    obtain ⟨x, hx⟩ := hs (k y)
    exact ⟨⟨x, y, hx.symm⟩, hk.injective ((hpk _).trans hx)⟩
  · intro x y hxy hx0
    refine Subtype.ext (hinj x y (by rw [← hpk, ← hpk, hxy]) ?_ ?_)
    · intro h
      exact hx0 (hk.injective (by rw [hpk, h, hka]))
    · intro h
      exact hkb (h ▸ x.2)
  · intro x hx
    have h1 : F₀ x = a := by rw [← hpk, hx, hka]
    have hxq : (x : X) ≠ q := fun h => hqa (by rw [← h1, h, hq])
    obtain ⟨e, he⟩ := hisur x hxq
    obtain ⟨z, rfl⟩ := hχ1 e ((hFa e).2 (by rw [he, h1]))
    exact ⟨z, Subtype.ext he⟩

end main

lemma onePoint_compl {n : ℕ} (q : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ ({q}ᶜ : Set (OnePoint (EuclideanSpace ℝ (Fin n))))) := by
  let e : OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let s := stereographic' n (e q)
  have h1 : s.source = {e q}ᶜ := stereographic'_source _
  have h2 : s.target = univ := stereographic'_target _
  have e2 : ({q}ᶜ : Set (OnePoint (EuclideanSpace ℝ (Fin n)))) ≃ₜ
      ({e q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    e.subtype (fun x => by simp)
  exact ⟨(Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr h2.symm).trans
    (s.toHomeomorphSourceTarget.symm.trans ((Homeomorph.setCongr h1).trans e2.symm)))⟩

theorem schoenflies_collar {n : ℕ} (s0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsOpenEmbedding Φ) {A : Set (EuclideanSpace ℝ (Fin n))} (hA0 : A.Nonempty)
    (hA : ∀ z, Φ z ∉ A) (hop : ∀ t, IsOpen (A ∪ Φ '' {z | z.2 < t}))
    (hcp : ∀ t, IsCompact (A ∪ Φ '' {z | z.2 ≤ t})) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ
      (A ∪ Φ '' {z | z.2 < 0} : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let P : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z => Real.exp z.2 • (z.1 : EuclideanSpace ℝ (Fin n))
  have hPc : Continuous P :=
    (Real.continuous_exp.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  have hPn : ∀ z, ‖P z‖ = Real.exp z.2 := by
    intro z
    have h1 : ‖(z.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 z.1.2
    show ‖Real.exp z.2 • (z.1 : EuclideanSpace ℝ (Fin n))‖ = _
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hPinj : ∀ z z', P z = P z' → z = z' := by
    intro z z' h
    have h1 : z.2 = z'.2 := Real.exp_injective (by rw [← hPn, ← hPn, h])
    have h2 : Real.exp z.2 • (z.1 : EuclideanSpace ℝ (Fin n)) =
        Real.exp z'.2 • (z'.1 : EuclideanSpace ℝ (Fin n)) := h
    rw [← h1] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective _ (Real.exp_pos z.2).ne' h2)) h1
  have hP0 : ∀ z, P z ≠ 0 := by
    intro z h
    have := hPn z
    rw [h, norm_zero] at this
    exact (Real.exp_pos z.2).ne this
  let f : EuclideanSpace ℝ (Fin n) → OnePoint (EuclideanSpace ℝ (Fin n)) := fun x =>
    if x ∈ A then ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))
    else Function.extend Φ
      (fun z => ((P z : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))))
      (fun _ => OnePoint.infty) x
  have fA : ∀ x ∈ A, f x = ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) :=
    fun x hx => if_pos hx
  have fΦ : ∀ z, f (Φ z) = ((P z : EuclideanSpace ℝ (Fin n)) : OnePoint _) := fun z =>
    (if_neg (hA z)).trans (hΦ.injective.extend_apply _ _ z)
  have fB : ∀ x, x ∉ A → (¬ ∃ z, Φ z = x) → f x = OnePoint.infty := fun x hx hz =>
    (if_neg hx).trans (Function.extend_apply' _ _ _ hz)
  have tri : ∀ x, x ∈ A ∨ (∃ z, Φ z = x) ∨ (x ∉ A ∧ ¬ ∃ z, Φ z = x) := fun x => by tauto
  have hinf : ∀ V ∈ 𝓝 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin n))),
      ∃ t : ℝ, ∀ x, x ∉ A ∪ Φ '' {z | z.2 ≤ t} → f x ∈ V := by
    intro V hV
    obtain ⟨hV0, K, -, hK, hKV⟩ := OnePoint.tendsto_nhds_infty.1
      (tendsto_id (x := 𝓝 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin n))))) V hV
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨Real.log (max R 1), fun x hx => ?_⟩
    rcases tri x with h | ⟨z, rfl⟩ | ⟨h1, h2⟩
    · exact absurd (Or.inl h) hx
    · rw [fΦ]
      refine hKV (fun hz => hx (Or.inr ⟨z, ?_, rfl⟩))
      have h3 := mem_closedBall_zero_iff.1 (hR hz)
      rw [hPn] at h3
      exact (Real.le_log_iff_exp_le (by positivity)).2 (h3.trans (le_max_left _ _))
    · rw [fB x h1 h2]; exact hV0
  let F₀ : OnePoint (EuclideanSpace ℝ (Fin n)) → OnePoint (EuclideanSpace ℝ (Fin n)) :=
    fun x => x.elim OnePoint.infty f
  have hF0 : F₀ OnePoint.infty = OnePoint.infty := rfl
  have hFf : ∀ x : EuclideanSpace ℝ (Fin n), F₀ x = f x := fun x => rfl
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases tri x with h | ⟨z, rfl⟩ | ⟨h1, h2⟩
    · intro V hV
      rw [fA x h] at hV
      have hV1 := OnePoint.continuous_coe.continuousAt hV
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.mem_map.1 hV1)
      rw [Filter.mem_map]
      filter_upwards [(hop (Real.log ε)).mem_nhds (Or.inl h)] with y hy
      rcases hy with hy | ⟨z, hz, rfl⟩
      · show f y ∈ V
        rw [fA y hy]
        exact hsub (mem_ball_self hε)
      · show f (Φ z) ∈ V
        rw [fΦ]
        refine hsub (mem_ball_zero_iff.2 ?_)
        rw [hPn]
        exact (Real.lt_log_iff_exp_lt hε).1 hz
    · rw [← hΦ.continuousAt_iff]
      have : f ∘ Φ = fun z => ((P z : EuclideanSpace ℝ (Fin n)) : OnePoint _) := funext fΦ
      rw [this]
      exact (OnePoint.continuous_coe.comp hPc).continuousAt
    · intro V hV
      rw [fB x h1 h2] at hV
      obtain ⟨t, ht⟩ := hinf V hV
      rw [Filter.mem_map]
      filter_upwards [(hcp t).isClosed.isOpen_compl.mem_nhds
        (show x ∈ (A ∪ Φ '' {z | z.2 ≤ t})ᶜ from fun hx => hx.elim h1
          fun ⟨z, _, hz⟩ => h2 ⟨z, hz⟩)] with y hy
      exact ht y hy
  have hFc : Continuous F₀ := by
    rw [continuous_iff_continuousAt]
    intro x
    induction x using OnePoint.rec with
    | infty =>
      refine OnePoint.continuousAt_infty.2 fun V hV => ?_
      obtain ⟨t, ht⟩ := hinf V hV
      exact ⟨_, (hcp t).isClosed, hcp t, fun x hx => ht x hx⟩
    | coe x => exact OnePoint.continuousAt_coe.2 hfc.continuousAt
  have hFs : Function.Surjective F₀ := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, rfl⟩
    | coe y =>
      rcases eq_or_ne y 0 with rfl | hy
      · obtain ⟨x, hx⟩ := hA0
        exact ⟨x, fA x hx⟩
      · have h1 : 0 < ‖y‖ := norm_pos_iff.2 hy
        refine ⟨(Φ (⟨‖y‖⁻¹ • y, ?_⟩, Real.log ‖y‖) : EuclideanSpace ℝ (Fin n)), ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
        · rw [hFf, fΦ]
          refine congrArg _ ?_
          show Real.exp (Real.log ‖y‖) • (‖y‖⁻¹ • y) = y
          rw [Real.exp_log h1, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  have hcoll : ∀ x, F₀ x ≠ ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) →
      F₀ x ≠ OnePoint.infty → ∃ z, x = (Φ z : OnePoint (EuclideanSpace ℝ (Fin n))) := by
    intro x h1 h2
    induction x using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe x =>
      rcases tri x with h | ⟨z, rfl⟩ | ⟨h3, h4⟩
      · exact absurd (fA x h) h1
      · exact ⟨z, rfl⟩
      · exact absurd (fB x h3 h4) h2
  have hinj : ∀ x x', F₀ x = F₀ x' → F₀ x ≠ ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) →
      F₀ x ≠ OnePoint.infty → x = x' := by
    intro x x' h h1 h2
    obtain ⟨z, rfl⟩ := hcoll x h1 h2
    obtain ⟨z', rfl⟩ := hcoll x' (h ▸ h1) (h ▸ h2)
    rw [hFf, hFf, fΦ, fΦ] at h
    rw [hPinj z z' (OnePoint.coe_injective h)]
  let k : EuclideanSpace ℝ (Fin n) → OnePoint (EuclideanSpace ℝ (Fin n)) := fun x =>
    ((Homeomorph.unitBall x : EuclideanSpace ℝ (Fin n)) : OnePoint _)
  have hk : IsOpenEmbedding k := OnePoint.isOpenEmbedding_coe.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hkr : ∀ y : EuclideanSpace ℝ (Fin n), (y : OnePoint _) ∈ range k ↔ ‖y‖ < 1 := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      rw [← OnePoint.coe_injective hx]
      exact mem_ball_zero_iff.1 (Homeomorph.unitBall x).2
    · intro hy
      refine ⟨Homeomorph.unitBall.symm ⟨y, mem_ball_zero_iff.2 hy⟩, ?_⟩
      exact congrArg (fun v : ball (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ((v : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))))
        (Homeomorph.unitBall.apply_symm_apply _)
  have hkinf : (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin n))) ∉ range k :=
    fun ⟨x, hx⟩ => OnePoint.coe_ne_infty _ hx
  have hs0 : (s0 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 s0.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨e⟩ := two_fibres hFc hFs (a := ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _))
    (b := OnePoint.infty) (q' := ((s0 : EuclideanSpace ℝ (Fin n)) : OnePoint _))
    (OnePoint.coe_ne_infty _) (fun h => hs0 (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty _) hinj onePoint_compl (onePoint_compl _) hk
    (congrArg _ Homeomorph.coe_unitBall_apply_zero) hkinf
  have hW : F₀ ⁻¹' range k = ((↑) : EuclideanSpace ℝ (Fin n) → OnePoint _) ''
      (A ∪ Φ '' {z | z.2 < 0}) := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      constructor
      · intro h; exact absurd h hkinf
      · rintro ⟨y, -, hy⟩; exact absurd hy (OnePoint.coe_ne_infty _)
    | coe x =>
      rw [OnePoint.coe_injective.mem_set_image, mem_preimage, hFf]
      rcases tri x with h | ⟨z, rfl⟩ | ⟨h3, h4⟩
      · rw [fA x h, hkr]
        simp [h]
      · rw [fΦ, hkr, hPn, Real.exp_lt_one_iff]
        constructor
        · intro h; exact Or.inr ⟨z, h, rfl⟩
        · rintro (h | ⟨z', hz', hzz⟩)
          · exact absurd h (hA z)
          · rwa [← hΦ.injective hzz]
      · rw [fB x h3 h4]
        constructor
        · intro h; exact absurd h hkinf
        · rintro (h | ⟨z', _, hzz⟩)
          · exact absurd h h3
          · exact absurd ⟨z', hzz⟩ h4
  exact ⟨e.trans ((Homeomorph.setCongr hW).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _).symm)⟩

theorem schoenflies_sublevel {n : ℕ} (s0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {X : Type*} [TopologicalSpace X] {ι : X → EuclideanSpace ℝ (Fin n)} (hι : IsOpenEmbedding ι)
    {g : X → ℝ} (hg : Continuous g) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcp : ∀ t, t < b → IsCompact {x | g x ≤ t})
    (e : {x // g x ∈ Ioo a b} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo a b)
    (he : ∀ x, ((e x).2 : ℝ) = g x) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ {x | g x < c}) := by
  let θ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ a ≤ c - ε ∧ c + ε ≤ b :=
    ⟨min (c - a) (b - c), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (c - a) (b - c)], by linarith [min_le_right (c - a) (b - c)]⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = θ 0 := ⟨_, rfl⟩
  have hr1 : -1 < r := hr ▸ (θ 0).2.1
  have hr2 : r < 1 := hr ▸ (θ 0).2.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c - ε * (1 + r) / 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = c + ε * (1 - r) / 2 := ⟨_, rfl⟩
  have ham : a < m := by nlinarith
  have hMb : M < b := by nlinarith
  let σ : ℝ → ℝ := fun τ => c + ε * ((θ τ : ℝ) - r) / 2
  have hσ0 : σ 0 = c := by
    show c + ε * ((θ 0 : ℝ) - r) / 2 = c
    rw [← hr]; ring
  have hσm : StrictMono σ := by
    intro x y hxy
    have h1 : (θ x : ℝ) < θ y := θ.strictMono hxy
    show c + ε * ((θ x : ℝ) - r) / 2 < c + ε * ((θ y : ℝ) - r) / 2
    nlinarith
  have hσr : range σ = Ioo m M := by
    ext y
    constructor
    · rintro ⟨τ, rfl⟩
      have h1 := (θ τ).2.1
      have h2 := (θ τ).2.2
      constructor
      · show m < c + ε * ((θ τ : ℝ) - r) / 2
        nlinarith
      · show c + ε * ((θ τ : ℝ) - r) / 2 < M
        nlinarith
    · rintro ⟨h1, h2⟩
      have h3 : r + 2 * (y - c) / ε ∈ Ioo (-1 : ℝ) 1 := by
        constructor
        · have : -(1 + r) < 2 * (y - c) / ε := by
            rw [lt_div_iff₀ hε]; nlinarith
          linarith
        · have : 2 * (y - c) / ε < 1 - r := by
            rw [div_lt_iff₀ hε]; nlinarith
          linarith
      refine ⟨θ.symm ⟨_, h3⟩, ?_⟩
      show c + ε * ((θ (θ.symm ⟨_, h3⟩) : ℝ) - r) / 2 = y
      rw [θ.apply_symm_apply]
      field_simp
      ring
  have hσi : ∀ τ, m < σ τ ∧ σ τ < M := fun τ => by
    have : σ τ ∈ Ioo m M := hσr ▸ mem_range_self τ
    exact this
  have hσo : IsOpenEmbedding σ :=
    ⟨hσm.isEmbedding_of_ordConnected (hσr ▸ ordConnected_Ioo), hσr ▸ isOpen_Ioo⟩
  let σ' : ℝ → Ioo a b := fun τ => ⟨σ τ, ham.trans (hσi τ).1, (hσi τ).2.trans hMb⟩
  have hσ' : IsOpenEmbedding σ' :=
    IsOpenEmbedding.of_comp σ' isOpen_Ioo.isOpenEmbedding_subtypeVal hσo
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z => ι (e.symm (Prod.map id σ' z))
  have hΦ : IsOpenEmbedding Φ :=
    hι.comp ((isOpen_Ioo.preimage hg).isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hσ')))
  have hge : ∀ z, g (e.symm z) = z.2 := fun z => by
    rw [← he, e.apply_symm_apply]
  have hback : ∀ x, m < g x → g x < M → ∃ z, Φ z = ι x ∧ σ z.2 = g x := by
    intro x h1 h2
    obtain ⟨τ, hτ⟩ : g x ∈ range σ := hσr ▸ ⟨h1, h2⟩
    have hx : g x ∈ Ioo a b := ⟨ham.trans h1, h2.trans hMb⟩
    refine ⟨((e ⟨x, hx⟩).1, τ), ?_, hτ⟩
    have h3 : Prod.map id σ' ((e ⟨x, hx⟩).1, τ) = e ⟨x, hx⟩ :=
      Prod.ext rfl (Subtype.ext (hτ.trans (he ⟨x, hx⟩).symm))
    show ι (e.symm (Prod.map id σ' ((e ⟨x, hx⟩).1, τ))) = ι x
    rw [h3, e.symm_apply_apply]
  have hlt : ∀ t, ι '' {x | g x ≤ m} ∪ Φ '' {z | z.2 < t} = ι '' {x | g x < σ t} := by
    intro t
    ext y
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨x, lt_of_le_of_lt hx (hσi t).1, rfl⟩
      · exact ⟨_, (hge _).trans_lt (hσm hz), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases le_or_gt (g x) m with h | h
      · exact Or.inl ⟨x, h, rfl⟩
      · obtain ⟨z, hz, hz2⟩ := hback x h (lt_trans hx (hσi t).2)
        exact Or.inr ⟨z, hσm.lt_iff_lt.1 (hz2.trans_lt hx), hz⟩
  have hle : ∀ t, ι '' {x | g x ≤ m} ∪ Φ '' {z | z.2 ≤ t} = ι '' {x | g x ≤ σ t} := by
    intro t
    ext y
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨x, le_trans hx (hσi t).1.le, rfl⟩
      · exact ⟨_, (hge _).trans_le (hσm.monotone hz), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases le_or_gt (g x) m with h | h
      · exact Or.inl ⟨x, h, rfl⟩
      · obtain ⟨z, hz, hz2⟩ := hback x h (lt_of_le_of_lt hx (hσi t).2)
        exact Or.inr ⟨z, hσm.le_iff_le.1 (hz2.trans_le hx), hz⟩
  have hmid : (a + m) / 2 ∈ Ioo a b := ⟨by linarith, by linarith [(hσi 0).1, (hσi 0).2]⟩
  obtain ⟨E1⟩ := schoenflies_collar s0 hΦ (A := ι '' {x | g x ≤ m})
    ⟨_, (e.symm (s0, ⟨_, hmid⟩)), (hge _).trans_le (by show (a + m) / 2 ≤ m; linarith), rfl⟩
    (by
      rintro z ⟨x, hx, hxz⟩
      have h1 := hι.injective hxz
      have h2 : g x ≤ m := hx
      rw [h1, hge] at h2
      exact absurd (hσi z.2).1 (not_lt.2 h2))
    (fun t => by
      rw [hlt]
      exact hι.isOpenMap _ (isOpen_Iio.preimage hg))
    (fun t => by
      rw [hle]
      exact (hcp _ ((hσi t).2.trans hMb)).image hι.continuous)
  have hW := hlt 0
  rw [hσ0] at hW
  exact ⟨E1.trans ((Homeomorph.setCongr hW).trans (hι.isEmbedding.homeomorphImage _).symm)⟩

theorem schoenflies_sublevel_pi {n : ℕ} (s0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {X : Type*} [TopologicalSpace X] {ι : X → (Fin n → ℝ)} (hι : IsOpenEmbedding ι)
    {g : X → ℝ} (hg : Continuous g) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcp : ∀ t, t < b → IsCompact {x | g x ≤ t})
    (e : {x // g x ∈ Ioo a b} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo a b)
    (he : ∀ x, ((e x).2 : ℝ) = g x) :
    Nonempty ({x | g x < c} ≃ₜ (Fin n → ℝ)) := by
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨E1⟩ := schoenflies_sublevel s0 (h.symm.isOpenEmbedding.comp hι) hg hac hcb hcp e he
  exact ⟨E1.symm.trans h⟩

theorem monotone_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {M : Type*} [TopologicalSpace M] {U : ℕ → Set M} (hU : Monotone U) (ho : ∀ n, IsOpen (U n))
    (hcov : ⋃ n, U n = univ) (he : ∀ n, Nonempty (E ≃ₜ U n)) : Nonempty (E ≃ₜ M) := by
  have e : ∀ n, E ≃ₜ U n := fun n => (he n).some
  have hu : ∀ n, IsOpenEmbedding (fun x => (e n x : M)) := fun n =>
    (ho n).isOpenEmbedding_subtypeVal.comp (e n).isOpenEmbedding
  have hran : ∀ n y, y ∈ U n → ∃ x, (e n x : M) = y := fun n y hy =>
    ⟨(e n).symm ⟨y, hy⟩, by rw [(e n).apply_symm_apply]⟩
  have hmem : ∀ x, ∃ n, x ∈ U n := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  have hT2 : T2Space M := by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    obtain ⟨x', hx'⟩ := hran (max i j) x (hU (le_max_left i j) hi)
    obtain ⟨y', hy'⟩ := hran (max i j) y (hU (le_max_right i j) hj)
    obtain ⟨V, V', hV, hV', hxV, hyV, hd⟩ := t2_separation
      (show x' ≠ y' from fun h => hxy (by rw [← hx', ← hy', h]))
    exact ⟨_, _, (hu _).isOpenMap _ hV, (hu _).isOpenMap _ hV', ⟨x', hxV, hx'⟩, ⟨y', hyV, hy'⟩,
      (disjoint_image_iff (hu _).injective).2 hd⟩
  refine homeo_of_cells
    (fun k => (fun x => (e k.unpair.1 x : M)) '' closedBall 0 (k.unpair.2 : ℝ))
    (fun k => (isCompact_closedBall _ _).image (hu _).continuous) (fun y => ?_) (fun C hC => ?_)
  · obtain ⟨n, hn⟩ := hmem y
    obtain ⟨x, hx⟩ := hran n y hn
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, k.unpair.1 = n ∧ k.unpair.2 = m :=
      ⟨Nat.pair n m, by simp, by simp⟩
    subst hk1
    subst hk2
    exact ⟨k, x, mem_closedBall_zero_iff.2 hm, hx⟩
  · obtain ⟨n, hn⟩ := hC.elim_directed_cover U ho (hcov ▸ subset_univ C) hU.directed_le
    exact ⟨_, hu n, fun y hy => hran n y (hn hy)⟩

end H3

namespace H4
open MF

lemma mem_box {z : ℝ × ℝ} : z ∈ box ↔ |z.1| < 1 ∧ |z.2| < 1 := by
  simp only [box, mem_prod, mem_Ioo, abs_lt]

lemma box_open : IsOpen box := isOpen_Ioo.prod isOpen_Ioo

lemma lin_zero (a b : ℝ) (z : ℝ × ℝ) : lin a b 0 z = z := by simp [lin]

lemma lin_add (a b s t : ℝ) (z : ℝ × ℝ) : lin a b (s + t) z = lin a b s (lin a b t z) := by
  simp only [lin, mul_add, Real.exp_add, Prod.mk.injEq]; constructor <;> ring

variable {S : Type} [TopologicalSpace S]

def bsw : box ≃ₜ box where
  toFun z := ⟨z.1.swap, ⟨z.2.2, z.2.1⟩⟩
  invFun z := ⟨z.1.swap, ⟨z.2.2, z.2.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma flip_mem {s1 s2 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) {z : ℝ × ℝ}
    (hz : z ∈ box) : (s1 * z.1, s2 * z.2) ∈ box := by
  rw [mem_box] at *
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simpa using hz

def bfl (s1 s2 : ℝ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) : box ≃ₜ box where
  toFun z := ⟨(s1 * z.1.1, s2 * z.1.2), flip_mem h1 h2 z.2⟩
  invFun z := ⟨(s1 * z.1.1, s2 * z.1.2), flip_mem h1 h2 z.2⟩
  left_inv z := by
    apply Subtype.ext; apply Prod.ext <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
  right_inv z := by
    apply Subtype.ext; apply Prod.ext <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- time reversal -/
def rev (Y : Sys S) : Sys S where
  φ t x := Y.φ (-t) x
  cont := Y.cont.comp (by fun_prop : Continuous fun p : ℝ × S => (-p.1, p.2))
  zero x := by simp [Y.zero]
  add s t x := by rw [neg_add, Y.add]
  f x := -Y.f x
  fcont := Y.fcont.neg
  I := Y.I
  fin := Y.fin
  p := Y.p
  pinj := Y.pinj
  pfix i t := Y.pfix i _
  dec x hx s t hst := neg_lt_neg (Y.dec x hx (neg_lt_neg hst))
  a i := -Y.b i
  b i := -Y.a i
  sgn i := by rcases Y.sgn i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  χ i z := Y.χ i z.swap
  χemb i := (Y.χemb i).comp bsw.isOpenEmbedding
  χ0 i := Y.χ0 i
  χflow i z t hz hl := by
    have e : lin (Y.a i) (Y.b i) (-t) z.swap = (lin (-Y.b i) (-Y.a i) t z).swap := by
      simp [lin]
    have := Y.χflow i z.swap (-t) ⟨hz.2, hz.1⟩ (by rw [e]; exact ⟨hl.2, hl.1⟩)
    rw [this, e]

/-- reflection of the charts -/
def flip (Y : Sys S) (s1 s2 : ℝ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) : Sys S :=
  { Y with
    χ := fun i z => Y.χ i (s1 * z.1, s2 * z.2)
    χemb := fun i => (Y.χemb i).comp (bfl s1 s2 h1 h2).isOpenEmbedding
    χ0 := fun i => by
      have : ((s1 * (0 : ℝ × ℝ).1, s2 * (0 : ℝ × ℝ).2) : ℝ × ℝ) = 0 := by simp
      simp only [this]; exact Y.χ0 i
    χflow := fun i z t hz hl => by
      have e : lin (Y.a i) (Y.b i) t (s1 * z.1, s2 * z.2) =
          (s1 * (lin (Y.a i) (Y.b i) t z).1, s2 * (lin (Y.a i) (Y.b i) t z).2) := by
        simp only [lin, Prod.mk.injEq]; constructor <;> ring
      have := Y.χflow i (s1 * z.1, s2 * z.2) t (flip_mem h1 h2 hz)
        (by rw [e]; exact flip_mem h1 h2 hl)
      exact this.trans (by rw [e]) }

lemma emb0 {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z} (hf : Continuous f)
    (hi : Function.Injective f)
    (h : ∀ x, ∃ g : Z → X, g (f x) = x ∧ ContinuousAt g (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hi (isOpenMap_iff_nhds_le.2 fun x => ?_)
  obtain ⟨g, h1, h2, h3⟩ := h x
  have h4 : map (f ∘ g) (𝓝 (f x)) = 𝓝 (f x) := by
    rw [map_congr (show (f ∘ g) =ᶠ[𝓝 (f x)] id from h3), map_id]
  rw [← h4, ← map_map]
  refine map_mono ?_
  have := h2
  rwa [ContinuousAt, h1] at this

def φh (Y : Sys S) (t : ℝ) : S ≃ₜ S where
  toFun := Y.φ t
  invFun := Y.φ (-t)
  left_inv x := by rw [← Y.add]; simp [Y.zero]
  right_inv x := by rw [← Y.add]; simp [Y.zero]
  continuous_toFun := Y.cont.comp (by fun_prop : Continuous fun x : S => (t, x))
  continuous_invFun := Y.cont.comp (by fun_prop : Continuous fun x : S => (-t, x))

lemma φcont (Y : Sys S) (t : ℝ) : Continuous (Y.φ t) := (φh Y t).continuous
lemma φorb (Y : Sys S) (x : S) : Continuous (fun t => Y.φ t x) :=
  Y.cont.comp (by fun_prop : Continuous fun t : ℝ => (t, x))
lemma φinj (Y : Sys S) (t : ℝ) : Function.Injective (Y.φ t) := (φh Y t).injective
lemma φneg (Y : Sys S) (t : ℝ) (x : S) : Y.φ (-t) (Y.φ t x) = x := (φh Y t).left_inv x
lemma φneg' (Y : Sys S) (t : ℝ) (x : S) : Y.φ t (Y.φ (-t) x) = x := (φh Y t).right_inv x

lemma χinj (Y : Sys S) (i : Y.I) {z w : ℝ × ℝ} (hz : z ∈ box) (hw : w ∈ box)
    (h : Y.χ i z = Y.χ i w) : z = w :=
  congrArg Subtype.val ((Y.χemb i).injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) h)

lemma χcont (Y : Sys S) (i : Y.I) : ContinuousOn (Y.χ i) box :=
  continuousOn_iff_continuous_domRestrict.2 (Y.χemb i).continuous

lemma zero_box : (0 : ℝ × ℝ) ∈ box := by simp [mem_box]

lemma χnhds (Y : Sys S) (i : Y.I) {c : ℝ × ℝ} (hc : c ∈ box) :
    map (Y.χ i) (𝓝 c) = 𝓝 (Y.χ i c) := by
  have h := (Y.χemb i).map_nhds_eq ⟨c, hc⟩
  rw [← h, ← map_nhds_subtype_coe_eq_nhds hc (box_open.mem_nhds hc), map_map]; rfl

lemma emb (Y : Sys S) {μ : ℝ × ℝ → S} (hf : Continuous μ) (hi : Function.Injective μ)
    (h : ∀ z, ∃ i t c, ∃ k : ℝ × ℝ → ℝ × ℝ, c ∈ box ∧ k c = z ∧ ContinuousAt k c ∧
      ∀ᶠ u in 𝓝 c, μ (k u) = Y.φ t (Y.χ i u)) : IsOpenEmbedding μ := by
  refine .of_continuous_injective_isOpenMap hf hi (isOpenMap_iff_nhds_le.2 fun z => ?_)
  obtain ⟨i, t, c, k, hc, h1, h2, h3⟩ := h z
  have h4 : map (μ ∘ k) (𝓝 c) = 𝓝 (μ z) := by
    rw [map_congr (show (μ ∘ k) =ᶠ[𝓝 c] (Y.φ t ∘ Y.χ i) from h3), ← map_map, χnhds Y i hc,
      show map (Y.φ t) (𝓝 (Y.χ i c)) = 𝓝 (Y.φ t (Y.χ i c)) from (φh Y t).map_nhds_eq _,
      ← h3.self_of_nhds, h1]
  rw [← h4, ← map_map]
  refine map_mono ?_
  have := h2
  rwa [ContinuousAt, h1] at this

lemma χf (Y : Sys S) (i : Y.I) {z : ℝ × ℝ} {s t : ℝ} (hs : lin (Y.a i) (Y.b i) s z ∈ box)
    (ht : lin (Y.a i) (Y.b i) t z ∈ box) :
    Y.φ (-s) (Y.χ i (lin (Y.a i) (Y.b i) s z)) = Y.φ (-t) (Y.χ i (lin (Y.a i) (Y.b i) t z)) := by
  have e : lin (Y.a i) (Y.b i) t z = lin (Y.a i) (Y.b i) (t - s) (lin (Y.a i) (Y.b i) s z) := by
    rw [← lin_add]; simp
  have h := Y.χflow i _ (t - s) hs (by rw [← e]; exact ht)
  rw [e, ← h, ← Y.add]; congr 1; ring

section conv
variable [CompactSpace S] [T2Space S]

lemma conv (Y : Sys S) (x : S) : ∃ i, Tendsto (fun t => Y.φ t x) atTop (𝓝 (Y.p i)) := by
  by_cases hx : ∃ i, x = Y.p i
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨i, by simp only [Y.pfix]; exact tendsto_const_nhds⟩
  push Not at hx
  have hg := Y.dec x hx
  have hb : BddBelow (range fun t => Y.f (Y.φ t x)) :=
    (isCompact_range Y.fcont).bddBelow.mono (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
  have hL := tendsto_atTop_ciInf hg.antitone hb
  set L := ⨅ t, Y.f (Y.φ t x)
  have clus : ∀ y, MapClusterPt y atTop (fun t => Y.φ t x) → ∃ i, y = Y.p i := by
    intro y hy
    by_contra hn
    push Not at hn
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have key : ∀ s, Y.f (Y.φ s y) = L := by
      intro s
      have h1 : Tendsto (fun t => Y.f (Y.φ s (Y.φ t x))) U (𝓝 (Y.f (Y.φ s y))) :=
        ((Y.fcont.comp (φcont Y s)).tendsto y).comp hUy
      have h2 : Tendsto (fun t => Y.f (Y.φ s (Y.φ t x))) U (𝓝 L) := by
        have := (hL.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).mono_left hU
        refine this.congr fun t => ?_
        simp [Y.add]
      exact tendsto_nhds_unique h1 h2
    have := Y.dec y hn (zero_lt_one' ℝ)
    simp only [key] at this
    exact lt_irrefl _ this
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun t => Y.φ t x) atTop)
  obtain ⟨i, rfl⟩ := clus y hy
  refine ⟨i, fun W hW => ?_⟩
  haveI := Y.fin
  have hF : IsClosed (Y.p '' {j | j ≠ i}) := (toFinite _).isClosed
  have hiF : Y.p i ∉ Y.p '' {j | j ≠ i} := by
    rintro ⟨j, hj, e⟩; exact hj (Y.pinj e)
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hW (hF.isOpen_compl.mem_nhds hiF))
  have hfr : ∀ᶠ t in atTop, Y.φ t x ∉ C \ interior C := by
    by_contra hcon
    have hcon' : ∃ᶠ t in atTop, Y.φ t x ∈ C \ interior C := by
      simpa [Filter.Frequently] using hcon
    obtain ⟨y, hyC, hy'⟩ := ((hCc.sdiff isOpen_interior).isCompact).exists_mapClusterPt_of_frequently hcon'
    obtain ⟨j, rfl⟩ := clus y hy'
    by_cases hj : j = i
    · subst hj; exact hyC.2 (mem_interior_iff_mem_nhds.2 hC)
    · exact (hCs hyC.1).2 ⟨j, hj, rfl⟩
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 hfr
  have hy2 : ∃ᶠ t in atTop, Y.φ t x ∈ interior C :=
    mapClusterPt_iff_frequently.1 hy _ (interior_mem_nhds.2 hC)
  obtain ⟨t1, ht1, ht1C⟩ := (frequently_atTop.1 hy2) t0
  have hpre : IsPreconnected ((fun t => Y.φ t x) '' Ici t1) :=
    isPreconnected_Ici.image _ (φorb Y x).continuousOn
  have hsub := hpre.subset_left_of_subset_union isOpen_interior hCc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h : Y.φ t x ∈ C
      · left; by_contra h'; exact ht0 t (le_trans ht1 ht) ⟨h, h'⟩
      · right; exact h) (Set.nonempty_of_mem (x := Y.φ t1 x) ⟨mem_image_of_mem (fun t => Y.φ t x) (mem_Ici.2 le_rfl), ht1C⟩)
  show ∀ᶠ t in atTop, Y.φ t x ∈ W
  filter_upwards [eventually_ge_atTop t1] with t ht
  have h5 : Y.φ t x ∈ interior C := hsub (mem_image_of_mem (fun t => Y.φ t x) (mem_Ici.2 ht))
  exact (hCs (interior_subset h5)).1

lemma flim (Y : Sys S) {x : S} {i : Y.I} (h : Tendsto (fun t => Y.φ t x) atTop (𝓝 (Y.p i)))
    (hx : x ≠ Y.p i) : Y.f (Y.p i) < Y.f x := by
  have hn : ∀ j, x ≠ Y.p j := by
    rintro j rfl
    simp only [Y.pfix] at h
    exact hx (tendsto_nhds_unique tendsto_const_nhds h)
  have hg := Y.dec x hn
  have h1 : Tendsto (fun t => Y.f (Y.φ t x)) atTop (𝓝 (Y.f (Y.p i))) := (Y.fcont.tendsto _).comp h
  have h2 := hg.antitone.le_of_tendsto h1 1
  have h3 := hg (zero_lt_one' ℝ)
  simp only [Y.zero] at h3 h2
  linarith

lemma basin (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = -1) :
    ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧
      range μ = {x | Tendsto (fun t => Y.φ t x) atTop (𝓝 (Y.p i))} ∧ μ 0 = Y.p i ∧
      ∀ t z, Y.φ t (μ z) = μ (lin (-1) (-1) t z) := by
  let τ : ℝ × ℝ → ℝ := fun z => Real.log (1 + |z.1| + |z.2|)
  have hpos : ∀ z : ℝ × ℝ, 0 < 1 + |z.1| + |z.2| := fun z => by positivity
  have hτ : ∀ z t, τ z ≤ t → lin (-1) (-1) t z ∈ box := by
    intro z t ht
    have h1 : 1 + |z.1| + |z.2| ≤ Real.exp t := by
      rw [← Real.exp_log (hpos z)]; exact Real.exp_le_exp.2 ht
    have h2 : Real.exp (-1 * t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-1 * t)
    rw [mem_box]; simp only [lin, abs_mul, abs_of_pos h3]
    constructor <;> nlinarith [abs_nonneg z.1, abs_nonneg z.2]
  let μ : ℝ × ℝ → S := fun z => Y.φ (-(τ z)) (Y.χ i (lin (-1) (-1) (τ z) z))
  have K : ∀ z t, lin (-1) (-1) t z ∈ box → μ z = Y.φ (-t) (Y.χ i (lin (-1) (-1) t z)) := by
    intro z t ht
    have := χf Y i (z := z) (s := τ z) (t := t) (by rw [ha, hb]; exact hτ z _ le_rfl)
      (by rw [ha, hb]; exact ht)
    rwa [ha, hb] at this
  have τc : Continuous τ := by
    apply Continuous.log (by fun_prop); intro z; exact (hpos z).ne'
  have linc : Continuous fun q : ℝ × (ℝ × ℝ) => lin (-1) (-1) q.1 q.2 := by
    unfold lin; fun_prop
  have μc : Continuous μ := by
    have h1 : Continuous fun z => Y.χ i (lin (-1) (-1) (τ z) z) :=
      (χcont Y i).comp_continuous (linc.comp (by fun_prop : Continuous fun z => (τ z, z)))
        (fun z => hτ z _ le_rfl)
    exact Y.cont.comp (by fun_prop : Continuous fun z => (-(τ z), Y.χ i (lin (-1) (-1) (τ z) z)))
  have inv : ∀ t (u : ℝ × ℝ), lin (-1) (-1) t (lin (-1) (-1) (-t) u) = u := by
    intro t u; rw [← lin_add]; simp [lin_zero]
  have eqv : ∀ t z, Y.φ t (μ z) = μ (lin (-1) (-1) t z) := by
    intro t z
    have h1 := hτ z (max (τ z) (τ (lin (-1) (-1) t z) + t)) (le_max_left _ _)
    set m := max (τ z) (τ (lin (-1) (-1) t z) + t)
    have e : lin (-1) (-1) (m - t) (lin (-1) (-1) t z) = lin (-1) (-1) m z := by
      rw [← lin_add]; simp
    rw [K z m h1, K (lin (-1) (-1) t z) (m - t) (by rw [e]; exact h1), e, ← Y.add]
    congr 1; ring
  have μ0 : μ 0 = Y.p i := by
    have e : lin (-1) (-1) 0 (0 : ℝ × ℝ) = 0 := by simp [lin]
    rw [K 0 0 (by rw [e]; exact zero_box), e, Y.χ0]; simp [Y.zero]
  refine ⟨μ, emb Y μc ?_ ?_, ?_, μ0, eqv⟩
  · intro z w h
    have h1 := hτ z (max (τ z) (τ w)) (le_max_left _ _)
    have h2 := hτ w (max (τ z) (τ w)) (le_max_right _ _)
    rw [K z _ h1, K w _ h2] at h
    have := congrArg (lin (-1) (-1) (-(max (τ z) (τ w)))) (χinj Y i h1 h2 (φinj Y _ h))
    simpa [← lin_add, lin_zero] using this
  · intro z
    refine ⟨i, -(τ z), lin (-1) (-1) (τ z) z, lin (-1) (-1) (-(τ z)), hτ z _ le_rfl, ?_, ?_, ?_⟩
    · rw [← lin_add]; simp [lin_zero]
    · exact (linc.comp (by fun_prop : Continuous fun u => (-(τ z), u))).continuousAt
    · filter_upwards [box_open.mem_nhds (hτ z _ le_rfl)] with u hu
      rw [K _ (τ z) (by rw [inv]; exact hu), inv]
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp only [mem_setOf_eq, eqv]
      rw [← μ0]
      refine (μc.tendsto 0).comp ?_
      have h1 : Tendsto (fun t : ℝ => Real.exp (-1 * t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero
      have := (h1.mul_const z.1).prodMk_nhds (h1.mul_const z.2)
      rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]
      simpa [lin] using this
    · intro hx
      have h1 : Y.χ i '' box ∈ 𝓝 (Y.p i) := by
        rw [← Y.χ0 i, ← χnhds Y i zero_box]; exact image_mem_map (box_open.mem_nhds zero_box)
      obtain ⟨t, z, hz, e⟩ := (hx.eventually h1).exists
      refine ⟨lin (-1) (-1) (-t) z, ?_⟩
      have h0 : μ z = Y.χ i z := by
        rw [K z 0 (by rw [lin_zero]; exact hz), lin_zero]; simp [Y.zero]
      rw [← eqv, h0, e, φneg]

lemma stab (Y : Sys S) (i : Y.I) (hb : Y.b i = 1) (x : S)
    (h : Tendsto (fun t => Y.φ t x) atTop (𝓝 (Y.p i))) :
    x = Y.p i ∨ (Y.a i = -1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ t, x = Y.φ t (Y.χ i (s / 2, 0))) := by
  let B : Set (ℝ × ℝ) := Ioo (-(1/2)) (1/2) ×ˢ Ioo (-(1/2)) (1/2)
  have hB : ∀ z, z ∈ B ↔ |z.1| < 1/2 ∧ |z.2| < 1/2 := by
    intro z; simp only [B, mem_prod, mem_Ioo, abs_lt]
  have Bo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have h0B : (0 : ℝ × ℝ) ∈ B := by rw [hB]; norm_num
  have h1 : Y.χ i '' B ∈ 𝓝 (Y.p i) := by
    rw [← Y.χ0 i, ← χnhds Y i zero_box]; exact image_mem_map (Bo.mem_nhds h0B)
  have hBb : ∀ z, z ∈ B → z ∈ box := fun z hz => by
    rw [hB] at hz; rw [mem_box]; constructor <;> linarith [hz.1, hz.2]
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (h.eventually h1)
  obtain ⟨z, hz, ez⟩ := ht0 t0 le_rfl
  have ex : ∀ s, 0 ≤ s → lin (Y.a i) (Y.b i) s z ∈ box → lin (Y.a i) (Y.b i) s z ∈ B := by
    intro s hs hl
    obtain ⟨w, hw, ew⟩ := ht0 (s + t0) (by linarith)
    have : Y.χ i (lin (Y.a i) (Y.b i) s z) = Y.χ i w := by
      rw [ew, Y.add, ← ez, Y.χflow i z s (hBb z hz) hl]
    rw [χinj Y i hl (hBb w hw) this]; exact hw
  have hx : x = Y.φ (-t0) (Y.χ i z) := by rw [ez, φneg]
  have hz' := (hB z).1 hz
  have hexp : ∀ N : ℝ, 0 < N → N < 1/2 → ∃ s, 0 ≤ s ∧ Real.exp s = 1 / (2 * N) := by
    intro N h0 h1
    refine ⟨Real.log (1 / (2 * N)), Real.log_nonneg ?_, Real.exp_log (by positivity)⟩
    rw [le_div_iff₀ (by positivity)]; linarith
  rcases Y.sgn i with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hb] at h2; norm_num at h2
  · left
    by_cases h0 : z = 0
    · rw [hx, h0, Y.χ0, Y.pfix]
    exfalso
    have hN : 0 < max |z.1| |z.2| := by
      by_contra hc
      have h3 := le_max_left |z.1| |z.2|
      have h4 := le_max_right |z.1| |z.2|
      exact h0 (Prod.ext (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
        (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))))
    obtain ⟨s, hs, es⟩ := hexp _ hN (max_lt hz'.1 hz'.2)
    set N := max |z.1| |z.2|
    have hl : lin (Y.a i) (Y.b i) s z = (1 / (2 * N) * z.1, 1 / (2 * N) * z.2) := by
      simp [lin, h1, h2, es]
    have e1 : |1 / (2 * N) * z.1| = |z.1| / N / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]; field_simp
    have e2 : |1 / (2 * N) * z.2| = |z.2| / N / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]; field_simp
    have l1 : |z.1| / N ≤ 1 := (div_le_one hN).2 (le_max_left _ _)
    have l2 : |z.2| / N ≤ 1 := (div_le_one hN).2 (le_max_right _ _)
    have h3 := ex s hs (by rw [hl, mem_box]; simp only [e1, e2]; constructor <;> linarith)
    rw [hl, hB] at h3
    simp only [e1, e2] at h3
    rcases max_choice |z.1| |z.2| with h4 | h4
    · have : |z.1| / N = 1 := by rw [← h4]; exact div_self hN.ne'
      linarith [h3.1]
    · have : |z.2| / N = 1 := by rw [← h4]; exact div_self hN.ne'
      linarith [h3.2]
  · have hy : z.2 = 0 := by
      by_contra hy
      have hN : 0 < |z.2| := abs_pos.2 hy
      obtain ⟨s, hs, es⟩ := hexp _ hN hz'.2
      have hl : lin (Y.a i) (Y.b i) s z = (Real.exp (-s) * z.1, 1 / (2 * |z.2|) * z.2) := by
        simp [lin, h1, h2, es]
      have e1 : |Real.exp (-s) * z.1| ≤ |z.1| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [abs_nonneg z.1]
      have e2 : |1 / (2 * |z.2|) * z.2| = 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]; field_simp
      have h3 := ex s hs (by
        rw [hl, mem_box]; simp only [e2]; constructor
        · linarith [hz'.1]
        · norm_num)
      rw [hl, hB] at h3
      simp only [e2] at h3
      linarith [h3.2]
    by_cases h0 : z.1 = 0
    · left; rw [hx, show z = 0 from Prod.ext h0 hy, Y.χ0, Y.pfix]
    right
    refine ⟨h1, SignType.sign z.1, ?_, ?_⟩
    · rcases lt_or_gt_of_ne h0 with h | h <;> simp [h]
    · obtain ⟨s, hs, es⟩ := hexp _ (abs_pos.2 h0) hz'.1
      have hs1 : ((SignType.sign z.1 : ℝ) / 2, (0:ℝ)) ∈ box := by
        rw [mem_box]; rcases lt_or_gt_of_ne h0 with h | h <;> simp [h] <;> norm_num
      have hl : lin (Y.a i) (Y.b i) s ((SignType.sign z.1 : ℝ) / 2, (0:ℝ)) = z := by
        have : Real.exp (-s) = 2 * |z.1| := by rw [Real.exp_neg, es]; simp
        refine Prod.ext ?_ ?_
        · simp only [lin, h1, neg_mul, one_mul, this]
          have := sign_mul_abs z.1
          linarith
        · simp [lin, hy]
      refine ⟨-t0 + s, ?_⟩
      rw [Y.add, Y.χflow i _ s hs1 (by rw [hl]; exact hBb z hz), hl]
      exact hx
end conv

section planar
open Complex

lemma strip {c : ℝ} (hc : 0 < c) :
    IsOpenEmbedding (fun z : ℝ × ℝ => Complex.exp (z.2 +
      (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi : ℝ) * I)) ∧
    range (fun z : ℝ × ℝ => Complex.exp (z.2 +
      (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi : ℝ) * I)) = slitPlane := by
  set K : ℝ × ℝ → ℂ := fun z => Complex.exp (z.2 +
      (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi : ℝ) * I) with hK
  have hd : ∀ u, 0 < Real.exp u + c := fun u => by have := Real.exp_pos u; linarith
  have hs : ∀ u, 0 < Real.exp u / (Real.exp u + c) ∧ Real.exp u / (Real.exp u + c) < 1 := by
    intro u; refine ⟨div_pos (Real.exp_pos u) (hd u), ?_⟩
    rw [div_lt_one (hd u)]; linarith
  have hpi := Real.pi_pos
  have harg : ∀ z : ℝ × ℝ, arg (K z) = 2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi := by
    intro z
    have h := hs z.1
    rw [← log_im, hK]
    simp only
    rw [Complex.log_exp]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
      nlinarith
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
      nlinarith
  have hnorm : ∀ z : ℝ × ℝ, ‖K z‖ = Real.exp z.2 := by
    intro z; rw [hK]; simp only [Complex.norm_exp]; congr 1; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have hslit : ∀ z, K z ∈ slitPlane := by
    intro z
    rw [mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [harg]; have h := hs z.1; intro h'; nlinarith
  let g : ℂ → ℝ × ℝ := fun w => (Real.log (c * ((arg w + Real.pi) / (2 * Real.pi) /
    (1 - (arg w + Real.pi) / (2 * Real.pi)))), Real.log ‖w‖)
  have gK : ∀ z, g (K z) = z := by
    intro z
    refine Prod.ext ?_ ?_
    · simp only [g, harg]
      have h := hd z.1
      have e : c * ((2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi + Real.pi) / (2 * Real.pi) /
        (1 - (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi + Real.pi) / (2 * Real.pi)))
          = Real.exp z.1 := by
        have e1 : (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi + Real.pi) / (2 * Real.pi)
          = Real.exp z.1 / (Real.exp z.1 + c) := by field_simp; ring
        have e2 : 1 - Real.exp z.1 / (Real.exp z.1 + c) = c / (Real.exp z.1 + c) := by
          field_simp; ring
        rw [e1, e2]; field_simp
      rw [e, Real.log_exp]
    · simp only [g, hnorm, Real.log_exp]
  have hsw : ∀ w ∈ slitPlane, 0 < (arg w + Real.pi) / (2 * Real.pi) ∧
      (arg w + Real.pi) / (2 * Real.pi) < 1 := by
    intro w hw
    have h1 := (mem_slitPlane_iff_arg.1 hw).1
    have h2 := neg_pi_lt_arg w
    have h3 := lt_of_le_of_ne (arg_le_pi w) h1
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by positivity)]; linarith
  have Kg : ∀ w ∈ slitPlane, K (g w) = w := by
    intro w hw
    obtain ⟨h1, h2⟩ := hsw w hw
    have hw0 := slitPlane_ne_zero hw
    set s := (arg w + Real.pi) / (2 * Real.pi) with hsdef
    have h3 : 0 < 1 - s := by linarith
    have e1 : Real.exp (Real.log (c * (s / (1 - s)))) = c * (s / (1 - s)) := Real.exp_log (by positivity)
    have e2 : c * (s / (1 - s)) / (c * (s / (1 - s)) + c) = s := by field_simp; ring
    have e3 : 2 * Real.pi * s - Real.pi = arg w := by rw [hsdef]; field_simp; ring
    simp only [hK, g, ← hsdef]
    rw [e1, e2, e3]
    conv_rhs => rw [← Complex.exp_log hw0]
    congr 1
  have gc : ∀ w ∈ slitPlane, ContinuousAt g w := by
    intro w hw
    obtain ⟨h1, h2⟩ := hsw w hw
    have ha := continuousAt_arg hw
    have hs' : ContinuousAt (fun w => (arg w + Real.pi) / (2 * Real.pi)) w :=
      (ha.add continuousAt_const).div_const _
    refine ContinuousAt.prodMk ?_ ?_
    · refine ContinuousAt.log (continuousAt_const.mul (hs'.div (continuousAt_const.sub hs') ?_)) ?_
      · exact (by linarith : (0:ℝ) < 1 - (arg w + Real.pi) / (2 * Real.pi)).ne'
      · have h3 : 0 < 1 - (arg w + Real.pi) / (2 * Real.pi) := by linarith
        exact (mul_pos hc (div_pos h1 h3)).ne'
    · exact ContinuousAt.log continuous_norm.continuousAt (norm_ne_zero_iff.2 (slitPlane_ne_zero hw))
  constructor
  · refine emb0 ?_ (fun z w h => by rw [← gK z, ← gK w]; exact congrArg g h) ?_
    · have : Continuous fun z : ℝ × ℝ => Real.exp z.1 / (Real.exp z.1 + c) :=
        (by fun_prop : Continuous fun z : ℝ × ℝ => Real.exp z.1).div (by fun_prop) (fun z => (hd z.1).ne')
      simp only [hK]
      fun_prop
    · intro z
      refine ⟨g, gK z, gc _ (hslit z), ?_⟩
      filter_upwards [isOpen_slitPlane.mem_nhds (hslit z)] with w hw using Kg w hw
  · ext w
    exact ⟨by rintro ⟨z, rfl⟩; exact hslit z, fun hw => ⟨g w, Kg w hw⟩⟩

lemma polar (w : ℂ) : w = ‖w‖ * Complex.exp (arg w * I) := (norm_mul_exp_arg_mul_I w).symm

lemma planar_mono {Q : ℝ → ℂ} {d m : ℝ} (hm0 : 0 < m) (hmd : m < d)
    (hQ : ContinuousOn Q (Ioo 0 d)) (hs : ∀ y ∈ Ioo 0 d, Q y ∈ slitPlane)
    (hm : StrictMonoOn (fun y => arg (Q y)) (Ioo 0 d)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∃ κ : ℝ × ℝ → ℂ, IsOpenEmbedding κ ∧
      range κ = {w | ∃ r : ℝ, 0 ≤ r ∧ w = r * C}ᶜ ∧
      κ '' {z | z.1 < 0} = {w | ∃ l : ℝ, 0 < l ∧ ∃ y, 0 < y ∧ y < m ∧ w = l * Q y} ∧
      ∀ N ∈ 𝓝 C, ∀ ε > 0, ∃ y, 0 < y ∧ y < ε ∧ y < d ∧ ∃ l : ℝ, 0 < l ∧ (l : ℂ) * Q y ∈ N := by
  have hpi := Real.pi_pos
  have hd : 0 < d := hm0.trans hmd
  set Θ : ℝ → ℝ := fun y => arg (Q y) with hΘ
  have hΘc : ContinuousOn Θ (Ioo 0 d) := fun y hy =>
    (continuousAt_arg (hs y hy)).comp_continuousWithinAt (hQ y hy)
  have hbd : BddBelow (Θ '' Ioo 0 d) :=
    ⟨-Real.pi, by rintro _ ⟨y, _, rfl⟩; exact (neg_pi_lt_arg _).le⟩
  have hne : (Θ '' Ioo 0 d).Nonempty := ⟨_, m, ⟨hm0, hmd⟩, rfl⟩
  set α := sInf (Θ '' Ioo 0 d) with hα
  have hα1 : ∀ y ∈ Ioo 0 d, α < Θ y := by
    intro y hy
    have h1 : y / 2 ∈ Ioo 0 d := ⟨by linarith [hy.1], by linarith [hy.1, hy.2]⟩
    exact (csInf_le hbd ⟨_, h1, rfl⟩).trans_lt (hm h1 hy (by linarith [hy.1]))
  have hα2 : -Real.pi ≤ α := le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact (neg_pi_lt_arg _).le)
  have hα3 : ∀ e > α, ∀ ε > 0, ∃ y, 0 < y ∧ y < ε ∧ y < d ∧ Θ y < e := by
    intro e he ε hε
    obtain ⟨_, ⟨y, hy, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt hne he
    have h1 : 0 < min y ε / 2 := by have := lt_min hy.1 hε; linarith
    have h2 := min_le_left y ε
    have h3 := min_le_right y ε
    refine ⟨min y ε / 2, h1, by linarith, by linarith [hy.2], ?_⟩
    exact (hm ⟨h1, by linarith [hy.2]⟩ hy (by linarith)).trans hy2
  have hmI : m ∈ Ioo 0 d := ⟨hm0, hmd⟩
  have hL0 : 0 < Θ m - α := by linarith [hα1 m hmI]
  have hL1 : Θ m - α < 2 * Real.pi := by
    have : Θ m < Real.pi := lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.1 (hs m hmI)).1
    linarith
  set c := 2 * Real.pi / (Θ m - α) - 1 with hcdef
  have hc : 0 < c := by rw [hcdef, sub_pos, lt_div_iff₀ hL0]; linarith
  obtain ⟨k1, k2⟩ := strip hc
  set K : ℝ × ℝ → ℂ := fun z => Complex.exp (z.2 +
      (2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) - Real.pi : ℝ) * I) with hK
  set ρ : ℂ := Complex.exp ((α + Real.pi : ℝ) * I) with hρ
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hC : -ρ = Complex.exp ((α : ℝ) * I) := by
    rw [hρ, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hform : ∀ z : ℝ × ℝ, ρ * K z = Complex.exp (z.2 +
      (α + 2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) : ℝ) * I) := by
    intro z; rw [hρ, hK]; simp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : ∀ (θ l : ℝ), 0 < l → Complex.exp ((Real.log l : ℝ) + (θ : ℝ) * I) = l * Complex.exp (θ * I) := by
    intro θ l hl
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hl]
  refine ⟨-ρ, neg_ne_zero.2 hρ0, fun z => ρ * K z, ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ ρ hρ0).isOpenEmbedding.comp k1
  · ext w
    have h1 : w ∈ range (fun z => ρ * K z) ↔ ρ⁻¹ * w ∈ slitPlane := by
      rw [← k2]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨z, by simp [hρ0, hK]⟩
      · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩
        have hz' : K z = ρ⁻¹ * w := hz
        simp only [hz']; field_simp
    rw [h1, mem_compl_iff, mem_slitPlane_iff]
    constructor
    · rintro h ⟨r, hr, rfl⟩
      have : ρ⁻¹ * (r * -ρ) = ((-r : ℝ) : ℂ) := by push_cast; field_simp
      rw [this] at h
      simp only [ofReal_re, ofReal_im] at h
      rcases h with h | h
      · linarith
      · exact h rfl
    · intro h
      by_contra hcon
      push Not at hcon
      refine h ⟨-(ρ⁻¹ * w).re, by linarith [hcon.1], ?_⟩
      have : ρ⁻¹ * w = (((ρ⁻¹ * w).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hcon.2)
      have h2 : w = ρ * (ρ⁻¹ * w) := by field_simp
      conv_lhs => rw [h2, this]
      push_cast; ring
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz : z.1 < 0 := hz
      have he : Real.exp z.1 < 1 := Real.exp_lt_one_iff.2 hz
      have he0 := Real.exp_pos z.1
      set ψ := α + 2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) with hψ
      have h1 : α < ψ := by
        have : 0 < 2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) := by positivity
        linarith
      have h2 : ψ < Θ m := by
        have e1 : Real.exp z.1 / (Real.exp z.1 + c) < 1 / (1 + c) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have e2 : 2 * Real.pi * (1 / (1 + c)) = Θ m - α := by rw [hcdef]; field_simp; ring
        have : 2 * Real.pi * (Real.exp z.1 / (Real.exp z.1 + c)) < 2 * Real.pi * (1 / (1 + c)) :=
          mul_lt_mul_of_pos_left e1 (by positivity)
        linarith
      obtain ⟨y1, a1, a2, a3, a4⟩ := hα3 ψ h1 m hm0
      obtain ⟨y, hy, hy2⟩ := intermediate_value_Icc a2.le
        (hΘc.mono fun y hy => ⟨a1.trans_le hy.1, hy.2.trans_lt hmd⟩) ⟨a4.le, h2.le⟩
      have hym : y < m := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
      have hy0 : 0 < y := a1.trans_le hy.1
      have hQ0 : 0 < ‖Q y‖ := norm_pos_iff.2 (slitPlane_ne_zero (hs y ⟨hy0, hym.trans hmd⟩))
      refine ⟨Real.exp z.2 / ‖Q y‖, by positivity, y, hy0, hym, ?_⟩
      have hy2 : arg (Q y) = ψ := hy2
      simp only [hform]
      have p := polar (Q y)
      rw [hy2] at p
      rw [← hψ]
      calc Complex.exp (z.2 + (ψ : ℝ) * I) = (Real.exp z.2 : ℝ) * Complex.exp (ψ * I) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp]
        _ = ((Real.exp z.2 / ‖Q y‖ : ℝ) : ℂ) * (‖Q y‖ * Complex.exp (ψ * I)) := by
            rw [← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hQ0.ne']
        _ = _ := congrArg _ p.symm
    · rintro ⟨l, hl, y, hy0, hym, rfl⟩
      have hyI : y ∈ Ioo 0 d := ⟨hy0, hym.trans hmd⟩
      have hQ0 : 0 < ‖Q y‖ := norm_pos_iff.2 (slitPlane_ne_zero (hs y hyI))
      have h1 := hα1 y hyI
      have h2 : Θ y < Θ m := hm hyI hmI hym
      set s := (Θ y - α) / (2 * Real.pi) with hsd
      have s0 : 0 < s := div_pos (by linarith) (by positivity)
      have s1 : s < 1 := by rw [hsd, div_lt_one (by positivity)]; linarith
      have s2 : 0 < 1 - s := by linarith
      have s3 : s * (1 + c) < 1 := by
        have : 1 + c = 2 * Real.pi / (Θ m - α) := by rw [hcdef]; ring
        rw [this, hsd, div_mul_div_comm, div_lt_one (by positivity)]
        nlinarith
      have e1 : Real.exp (Real.log (c * (s / (1 - s)))) = c * (s / (1 - s)) := Real.exp_log (by positivity)
      have e2 : c * (s / (1 - s)) / (c * (s / (1 - s)) + c) = s := by field_simp; ring
      refine ⟨(Real.log (c * (s / (1 - s))), Real.log (l * ‖Q y‖)), ?_, ?_⟩
      · show Real.log (c * (s / (1 - s))) < 0
        refine Real.log_neg (by positivity) ?_
        rw [← mul_div_assoc, div_lt_one s2]; linarith
      · simp only [hform, e1, e2]
        have e3 : α + 2 * Real.pi * s = Θ y := by rw [hsd]; field_simp; ring
        rw [e3, hexp _ _ (by positivity)]
        conv_rhs => rw [polar (Q y)]
        push_cast; ring
  · intro N hN ε hε
    rw [hC] at hN
    have hcont : ContinuousAt (fun θ : ℝ => Complex.exp (θ * I)) α := by fun_prop
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 (hcont hN)
    obtain ⟨y, h1, h2, h3, h4⟩ := hα3 (α + e) (by linarith) ε hε
    have hyI : y ∈ Ioo 0 d := ⟨h1, h3⟩
    have hQ0 : 0 < ‖Q y‖ := norm_pos_iff.2 (slitPlane_ne_zero (hs y hyI))
    refine ⟨y, h1, h2, h3, ‖Q y‖⁻¹, by positivity, ?_⟩
    have h5 : Θ y ∈ ball α e := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hα1 y hyI]
    have h6 : Complex.exp (Θ y * I) ∈ N := hball h5
    have : ((‖Q y‖⁻¹ : ℝ) : ℂ) * Q y = Complex.exp (Θ y * I) := by
      refine (congrArg _ (polar (Q y))).trans ?_
      rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hQ0.ne', ofReal_one, one_mul]
    rw [this]; exact h6

lemma planar {q : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hq : ContinuousOn q (Ioo 0 d))
    (h0 : ∀ y ∈ Ioo 0 d, q y ≠ 0)
    (hinj : ∀ y ∈ Ioo 0 d, ∀ y' ∈ Ioo 0 d, ∀ l : ℝ, 0 < l → q y = l * q y' → y = y') :
    ∃ R : ℂ ≃ₜ ℂ, (∀ (r : ℝ) w, R (r * w) = r * R w) ∧ ∃ κ : ℝ × ℝ → ℂ, IsOpenEmbedding κ ∧
      range κ = {w | ∃ r : ℝ, 0 ≤ r ∧ w = r * R 1}ᶜ ∧
      κ '' {z | z.1 < 0} = {w | ∃ l : ℝ, 0 < l ∧ ∃ y, 0 < y ∧ y < d / 2 ∧ w = l * q y} ∧
      ∀ N ∈ 𝓝 (R 1), ∀ ε > 0, ∃ y, 0 < y ∧ y < ε ∧ y < d ∧ ∃ l : ℝ, 0 < l ∧ (l : ℂ) * q y ∈ N := by
  set d1 := 3 * d / 4 with hd1
  have hd1I : d1 ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
  set D := -q d1 with hD
  have hD0 : D ≠ 0 := neg_ne_zero.2 (h0 _ hd1I)
  have hsub : ∀ y ∈ Ioo 0 d1, y ∈ Ioo 0 d := fun y hy => ⟨hy.1, hy.2.trans hd1I.2⟩
  have hs : ∀ y ∈ Ioo 0 d1, D⁻¹ * q y ∈ slitPlane := by
    intro y hy
    by_contra hcon
    rw [mem_slitPlane_iff] at hcon
    push Not at hcon
    have e : D⁻¹ * q y = (((D⁻¹ * q y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hcon.2)
    set r := (D⁻¹ * q y).re
    have e2 : q y = ((-r : ℝ) : ℂ) * q d1 := by
      have : q y = D * (D⁻¹ * q y) := by field_simp
      rw [this, e, hD]; push_cast; ring
    have hr : r ≠ 0 := by rintro h; rw [h] at e2; simp at e2; exact h0 y (hsub y hy) e2
    exact hy.2.ne (hinj y (hsub y hy) d1 hd1I (-r) (by have := lt_of_le_of_ne hcon.1 hr; linarith) e2)
  have hQc : ContinuousOn (fun y => D⁻¹ * q y) (Ioo 0 d1) := continuousOn_const.mul (hq.mono hsub)
  have hΘc : ContinuousOn (fun y => arg (D⁻¹ * q y)) (Ioo 0 d1) := fun y hy =>
    ContinuousAt.comp_continuousWithinAt (f := fun y => D⁻¹ * q y) (g := arg)
      (continuousAt_arg (hs y hy)) (hQc y hy)
  have hΘi : InjOn (fun y => arg (D⁻¹ * q y)) (Ioo 0 d1) := by
    intro y hy y' hy' h
    have h : arg (D⁻¹ * q y) = arg (D⁻¹ * q y') := h
    have n1 : 0 < ‖D⁻¹ * q y‖ := norm_pos_iff.2 (slitPlane_ne_zero (hs y hy))
    have n2 : 0 < ‖D⁻¹ * q y'‖ := norm_pos_iff.2 (slitPlane_ne_zero (hs y' hy'))
    refine hinj y (hsub y hy) y' (hsub y' hy') (‖D⁻¹ * q y‖ / ‖D⁻¹ * q y'‖) (by positivity) ?_
    have e1 := polar (D⁻¹ * q y)
    have e2 := polar (D⁻¹ * q y')
    rw [h] at e1
    have e3 : D⁻¹ * q y = ((‖D⁻¹ * q y‖ / ‖D⁻¹ * q y'‖ : ℝ) : ℂ) * (D⁻¹ * q y') := by
      refine e1.trans (Eq.trans ?_ (congrArg _ e2.symm))
      rw [← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ n2.ne']
    have e4 : q y = D * (D⁻¹ * q y) := by field_simp
    refine e4.trans ((congrArg _ e3).trans ?_)
    rw [mul_left_comm, mul_inv_cancel_left₀ hD0]
  have main : ∃ E : ℂ ≃ₜ ℂ, (∀ (r : ℝ) w, E (r * w) = r * E w) ∧ ∃ Q : ℝ → ℂ, (∀ y, E (Q y) = q y) ∧
      ContinuousOn Q (Ioo 0 d1) ∧ (∀ y ∈ Ioo 0 d1, Q y ∈ slitPlane) ∧
      StrictMonoOn (fun y => arg (Q y)) (Ioo 0 d1) := by
    rcases hΘc.strictMonoOn_of_injOn_Ioo hd1I.1 hΘi with h | h
    · refine ⟨Homeomorph.mulLeft₀ D hD0, ?_, fun y => D⁻¹ * q y, ?_, hQc, hs, h⟩
      · intro r w; simp only [Homeomorph.coe_mulLeft₀]; ring
      · intro y; simp only [Homeomorph.coe_mulLeft₀]; field_simp
    · refine ⟨conjCLE.toHomeomorph.trans (Homeomorph.mulLeft₀ D hD0), ?_,
        fun y => (starRingEnd ℂ) (D⁻¹ * q y), ?_, continuous_conj.comp_continuousOn hQc, ?_, ?_⟩
      · intro r w
        show D * (starRingEnd ℂ) (r * w) = r * (D * (starRingEnd ℂ) w)
        rw [map_mul, conj_ofReal]; ring
      · intro y
        show D * (starRingEnd ℂ) ((starRingEnd ℂ) (D⁻¹ * q y)) = q y
        rw [conj_conj]; field_simp
      · intro y hy
        exact mem_slitPlane_iff.2 ((mem_slitPlane_iff.1 (hs y hy)).imp
          (by rw [conj_re]; exact id) (by rw [conj_im]; exact neg_ne_zero.2))
      · intro y hy y' hy' hyy
        have h1 := h hy hy' hyy
        simp only [arg_conj, (mem_slitPlane_iff_arg.1 (hs y hy)).1,
          (mem_slitPlane_iff_arg.1 (hs y' hy')).1, if_false]
        exact neg_lt_neg h1
  obtain ⟨E, hE, Q, hEQ, c1, c2, c3⟩ := main
  obtain ⟨C, hC0, κ, k1, k2, k3, k4⟩ := planar_mono (m := d / 2) (by linarith) (by linarith) c1 c2 c3
  have hR1 : ((Homeomorph.mulLeft₀ C hC0).trans E) 1 = E C := by simp
  refine ⟨(Homeomorph.mulLeft₀ C hC0).trans E, ?_, E ∘ κ, E.isOpenEmbedding.comp k1, ?_, ?_, ?_⟩
  · intro r w
    show E (C * (r * w)) = r * E (C * w)
    rw [← hE]; congr 1; ring
  · rw [range_comp, k2, image_compl_eq E.bijective, hR1]
    congr 1
    ext w; constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, hE _ _⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, hE _ _⟩
  · rw [image_comp, k3]
    ext w; constructor
    · rintro ⟨_, ⟨l, hl, y, h1, h2, rfl⟩, rfl⟩; exact ⟨l, hl, y, h1, h2, by rw [hE, hEQ]⟩
    · rintro ⟨l, hl, y, h1, h2, rfl⟩; exact ⟨_, ⟨l, hl, y, h1, h2, rfl⟩, by rw [hE, hEQ]⟩
  · intro N hN ε hε
    rw [hR1] at hN
    obtain ⟨y, h1, h2, h3, l, hl, h4⟩ := k4 (E ⁻¹' N) (E.continuous.continuousAt hN) ε hε
    refine ⟨y, h1, h2, h3.trans hd1I.2, l, hl, ?_⟩
    have : E (l * Q y) ∈ N := h4
    rwa [hE, hEQ] at this
end planar

noncomputable def ψ (h : ℝ) : ℝ := h / max 1 (|h| + 1 / 2)
noncomputable def θ (y : ℝ) : ℝ := y / min 1 (2 * (1 - |y|))

lemma ψpos (h : ℝ) : 0 < max 1 (|h| + 1 / 2) := lt_of_lt_of_le one_pos (le_max_left _ _)
lemma ψcont : Continuous ψ := by
  unfold ψ; exact continuous_id.div (by fun_prop) (fun h => (ψpos h).ne')
lemma ψlt (h : ℝ) : |ψ h| < 1 := by
  rw [ψ, abs_div, abs_of_pos (ψpos h), div_lt_one (ψpos h)]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
lemma ψsmall {h : ℝ} (hh : |h| ≤ 1 / 2) : ψ h = h := by
  rw [ψ, max_eq_left (by linarith), div_one]
lemma ψ0 : ψ 0 = 0 := by simp [ψ]
lemma ψpos_iff (h : ℝ) : 0 < ψ h ↔ 0 < h := by
  rw [ψ]; exact ⟨fun h1 => by by_contra hc; push Not at hc; exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hc (ψpos h).le)), fun h1 => div_pos h1 (ψpos h)⟩
lemma ψneg (h : ℝ) : ψ (-h) = -ψ h := by simp [ψ, neg_div]
lemma θcont {y : ℝ} (hy : |y| < 1) : ContinuousAt θ y := by
  unfold θ
  refine continuousAt_id.div (by fun_prop) (ne_of_gt (lt_min one_pos (by linarith)))
lemma θψ (h : ℝ) : θ (ψ h) = h := by
  by_cases hh : |h| ≤ 1 / 2
  · rw [ψsmall hh, θ, min_eq_left (by linarith), div_one]
  · push Not at hh
    have h1 : 0 < |h| + 1 / 2 := by linarith
    have e : |ψ h| = |h| / (|h| + 1 / 2) := by
      rw [ψ, abs_div, abs_of_pos (ψpos h), max_eq_right (by linarith)]
    have e2 : 2 * (1 - |ψ h|) = 1 / (|h| + 1 / 2) := by rw [e]; field_simp; ring
    rw [θ, e2, min_eq_right (by rw [div_le_one h1]; linarith), ψ, max_eq_right (by linarith)]
    field_simp
lemma ψθ {y : ℝ} (hy : |y| < 1) : ψ (θ y) = y := by
  by_cases hh : |y| ≤ 1 / 2
  · rw [θ, min_eq_left (by linarith), div_one, ψsmall hh]
  · push Not at hh
    have h1 : 0 < 1 - |y| := by linarith
    have e : θ y = y / (2 * (1 - |y|)) := by rw [θ, min_eq_right (by linarith)]
    have e2 : |θ y| + 1 / 2 = 1 / (2 * (1 - |y|)) := by
      rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * (1 - |y|))]; field_simp; ring
    rw [ψ, e2, max_eq_right (by rw [le_div_iff₀ (by linarith)]; linarith), e]
    field_simp

section cells
variable [CompactSpace S] [T2Space S]

abbrev T (Y : Sys S) (m : Y.I) : Set S := {x | Tendsto (fun t => Y.φ t x) atTop (𝓝 (Y.p m))}

lemma sink_a (Y : Sys S) {m : Y.I} (h : Y.b m = -1) : Y.a m = -1 := by
  rcases Y.sgn m with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1
  · rw [h] at h2; norm_num at h2
  · exact h1

lemma T_open (Y : Sys S) {m : Y.I} (h : Y.b m = -1) : IsOpen (T Y m) := by
  obtain ⟨μ, h1, h2, _⟩ := basin Y m (sink_a Y h) h
  rw [T, ← h2]; exact h1.isOpen_range

lemma T_disj (Y : Sys S) {m m' : Y.I} {x : S} (h : x ∈ T Y m) (h' : x ∈ T Y m') : m = m' :=
  Y.pinj (tendsto_nhds_unique h h')

lemma T_fix (Y : Sys S) {i m : Y.I} (h : Y.p i ∈ T Y m) : i = m :=
  T_disj Y (by show Tendsto _ _ _; simp only [Y.pfix]; exact tendsto_const_nhds) h

lemma T_inv (Y : Sys S) {m : Y.I} {x : S} (h : x ∈ T Y m) (t : ℝ) : Y.φ t x ∈ T Y m := by
  have h1 : Tendsto (fun s => Y.φ (s + t) x) atTop (𝓝 (Y.p m)) :=
    Tendsto.comp h (tendsto_atTop_add_const_right atTop t tendsto_id)
  show Tendsto (fun s => Y.φ s (Y.φ t x)) atTop _
  simpa only [Y.add] using h1

lemma fanti (Y : Sys S) (x : S) {s t : ℝ} (h : s ≤ t) : Y.f (Y.φ t x) ≤ Y.f (Y.φ s x) := by
  by_cases hx : ∃ i, x = Y.p i
  · obtain ⟨i, rfl⟩ := hx; simp [Y.pfix]
  · push Not at hx; exact (Y.dec x hx).antitone h

lemma axis (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Y.χ i (s / 2, 0) ∈ T Y i ∧ Y.χ i (s / 2, 0) ≠ Y.p i := by
  have hb : (s / 2, (0:ℝ)) ∈ box := by
    rw [mem_box]; rcases hs with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  constructor
  · have h1 : ∀ t ≥ (0:ℝ), Y.χ i (Real.exp (-t) * (s / 2), 0) = Y.φ t (Y.χ i (s / 2, 0)) := by
      intro t ht
      have e : lin (Y.a i) (Y.b i) t (s / 2, 0) = (Real.exp (-t) * (s / 2), 0) := by simp [lin, ha]
      rw [Y.χflow i _ t hb, e]
      rw [e, mem_box]; rw [mem_box] at hb
      refine ⟨?_, by simp⟩
      simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : |s / 2| < 1 := hb.1
      nlinarith [abs_nonneg (s / 2)]
    have h2 : Tendsto (fun t : ℝ => ((Real.exp (-t) * (s / 2), 0) : ℝ × ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (s / 2)).prodMk_nhds
        (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℝ)))
      rw [show (0 : ℝ × ℝ) = (0 * (s / 2), 0) from Prod.ext (by simp) rfl]; exact this
    have h3 := ((χcont Y i).continuousAt (box_open.mem_nhds zero_box)).tendsto.comp h2
    rw [Y.χ0] at h3
    exact h3.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using h1 t ht)
  · intro h
    rw [← Y.χ0 i] at h
    have := congrArg Prod.fst (χinj Y i hb zero_box h)
    simp at this
    rcases hs with rfl | rfl <;> norm_num at this

def P1 (Y : Sys S) (i : Y.I) (δ : ℝ) : Prop := ∀ y y' t, |y| < δ → |y'| < δ →
  Y.φ t (Y.χ i (1 / 2, y)) = Y.χ i (1 / 2, y') → t = 0 ∧ y = y'
def P2 (Y : Sys S) (i : Y.I) (δ : ℝ) : Prop := ∀ (z : ℝ × ℝ) y, |z.1| < δ → |z.2| < δ → |y| < δ →
  Y.f (Y.χ i z) < Y.f (Y.χ i (1 / 2, y))
def P3 (Y : Sys S) (i : Y.I) (δ : ℝ) : Prop := ∀ y, y ≠ 0 → |y| < δ →
  ∃ m, Y.b m = -1 ∧ Y.χ i (1 / 2, y) ∈ T Y m

lemma half_box {y : ℝ} (hy : |y| < 1) : ((1:ℝ) / 2, y) ∈ box := by
  rw [mem_box]; refine ⟨?_, hy⟩; norm_num [abs_of_pos]

lemma sect (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧ P1 Y i δ ∧ P2 Y i δ := by
  have f1 : Y.f (Y.p i) < Y.f (Y.χ i (1 / 2, 0)) :=
    flim Y (axis Y i ha 1 (Or.inl rfl)).1 (axis Y i ha 1 (Or.inl rfl)).2
  have f2 : ∀ s : ℝ, s = 1 ∨ s = -1 → Y.f (Y.χ i (0, s / 2)) < Y.f (Y.p i) := by
    intro s hs
    have h := axis (rev Y) i (by simp [rev, hb]) s hs
    have := flim (rev Y) h.1 h.2
    exact neg_lt_neg_iff.1 this
  obtain ⟨M, m1, m2⟩ := exists_between f1
  have cχ : ∀ z ∈ box, ContinuousAt (fun z => Y.f (Y.χ i z)) z := fun z hz =>
    Y.fcont.continuousAt.comp ((χcont Y i).continuousAt (box_open.mem_nhds hz))
  have E1 : ∀ᶠ y in 𝓝 (0:ℝ), M < Y.f (Y.χ i (1 / 2, y)) := by
    have h1 : ContinuousAt (fun y : ℝ => Y.f (Y.χ i (1 / 2, y))) 0 :=
      ContinuousAt.comp (g := fun z => Y.f (Y.χ i z)) (f := fun y : ℝ => ((1:ℝ) / 2, y))
        (cχ _ (half_box (by simp))) (by fun_prop)
    exact h1.eventually (lt_mem_nhds m2)
  have E2 : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), Y.f (Y.χ i z) < M := by
    have h1 := cχ 0 zero_box
    refine h1.eventually (gt_mem_nhds ?_)
    simp only [Y.χ0]; exact m1
  have E3 : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ᶠ x in 𝓝 (0:ℝ), Y.f (Y.χ i (x, s / 2)) < Y.f (Y.p i) := by
    intro s hs
    have hbx : ((0:ℝ), s / 2) ∈ box := by
      rw [mem_box]; rcases hs with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
    have h1 : ContinuousAt (fun x : ℝ => Y.f (Y.χ i (x, s / 2))) 0 :=
      ContinuousAt.comp (g := fun z => Y.f (Y.χ i z)) (f := fun x : ℝ => (x, s / 2))
        (cχ _ hbx) (by fun_prop)
    exact h1.eventually (gt_mem_nhds (f2 s hs))
  obtain ⟨e1, p1, q1⟩ := Metric.eventually_nhds_iff.1 (E1.and ((E3 1 (Or.inl rfl)).and (E3 (-1) (Or.inr rfl))))
  obtain ⟨e2, p2, q2⟩ := Metric.eventually_nhds_iff.1 E2
  have hδ : 0 < min (1 / 4) (min e1 e2) := lt_min (by norm_num) (lt_min p1 p2)
  have l0 : min (1 / 4) (min e1 e2) ≤ 1 / 4 := min_le_left _ _
  have l1 : min (1 / 4) (min e1 e2) ≤ e1 := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : min (1 / 4) (min e1 e2) ≤ e2 := (min_le_right _ _).trans (min_le_right _ _)
  set δ := min (1 / 4) (min e1 e2)
  have r1 : ∀ y : ℝ, |y| < δ → M < Y.f (Y.χ i (1 / 2, y)) ∧ Y.f (Y.χ i (y, 1 / 2)) < Y.f (Y.p i) ∧
      Y.f (Y.χ i (y, (-1) / 2)) < Y.f (Y.p i) := fun y hy =>
    q1 (by rw [Real.dist_eq, sub_zero]; linarith)
  have key : ∀ y y' t, |y| < δ → |y'| < δ → 0 < t →
      Y.φ t (Y.χ i (1 / 2, y)) = Y.χ i (1 / 2, y') → False := by
    intro y y' t hy hy' ht h
    have bx := half_box (by linarith : |y| < 1)
    have bx' := half_box (by linarith : |y'| < 1)
    have hl : ∀ s, lin (Y.a i) (Y.b i) s (1 / 2, y) = (Real.exp (-s) * (1 / 2), Real.exp s * y) := by
      intro s; simp [lin, ha, hb]
    have hbs : ∀ s, 0 ≤ s → Real.exp s * |y| < 1 → lin (Y.a i) (Y.b i) s (1 / 2, y) ∈ box := by
      intro s hs h1
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h0 := Real.exp_pos (-s)
      rw [hl, mem_box]; simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine ⟨?_, h1⟩
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; linarith
    by_cases hc : Real.exp t * |y| < 1
    · have h1 := hbs t ht.le hc
      rw [Y.χflow i _ t bx h1] at h
      have h2 := congrArg Prod.fst (χinj Y i h1 bx' h)
      rw [hl] at h2
      simp only at h2
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    · push Not at hc
      have hy0 : 0 < |y| := by
        by_contra h0
        have : |y| = 0 := le_antisymm (by linarith) (abs_nonneg y)
        rw [this] at hc; norm_num at hc
      have es : Real.exp (Real.log (1 / (2 * |y|))) = 1 / (2 * |y|) := Real.exp_log (by positivity)
      set s := Real.log (1 / (2 * |y|))
      have s0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
      have st : s ≤ t := by
        rw [← Real.exp_le_exp, es, div_le_iff₀ (by positivity)]; linarith
      have h1 := hbs s s0 (by rw [es]; field_simp; norm_num)
      have h2 : lin (Y.a i) (Y.b i) s (1 / 2, y) = (|y|, y / |y| / 2) := by
        rw [hl, Real.exp_neg, es]; refine Prod.ext ?_ ?_
        · simp only; field_simp
        · simp only; field_simp
      have h3 := fanti Y (Y.χ i (1 / 2, y)) st
      rw [h, Y.χflow i _ s bx h1, h2] at h3
      have h4 := (r1 y' hy').1
      have h5 := (r1 |y| (by rwa [abs_abs])).2
      rcases lt_or_gt_of_ne (abs_pos.1 hy0) with h6 | h6
      · rw [show y / |y| = -1 by rw [abs_of_neg h6, div_neg, div_self h6.ne]] at h3
        linarith [h5.2]
      · rw [show y / |y| = 1 by rw [abs_of_pos h6, div_self h6.ne']] at h3
        linarith [h5.1]
  refine ⟨δ, hδ, by linarith, ?_, ?_⟩
  · intro y y' t hy hy' h
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact (key y' y (-t) hy' hy (by linarith) (by rw [← h, φneg])).elim
    · subst ht
      rw [Y.zero] at h
      exact ⟨rfl, congrArg Prod.snd (χinj Y i (half_box (by linarith)) (half_box (by linarith)) h)⟩
    · exact (key y y' t hy hy' ht h).elim
  · intro z y h1 h2 h3
    refine lt_trans (q2 ?_) (r1 y h3).1
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)

lemma good (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧ P1 Y i δ ∧ P2 Y i δ ∧ P3 Y i δ := by
  obtain ⟨δ, d0, d1, h1, h2⟩ := sect Y i ha hb
  let A : Y.I → ℝ → Set ℝ := fun j s => {y | |y| < δ ∧ ∃ t, Y.χ i (1 / 2, y) = Y.φ t (Y.χ j (s / 2, 0))}
  have hA : ∀ j s, (A j s).Finite := by
    intro j s
    refine Set.Subsingleton.finite ?_
    rintro y ⟨hy, t, e⟩ y' ⟨hy', t', e'⟩
    refine (h1 y y' (t' - t) hy hy' ?_).2
    rw [e, e', ← Y.add]; congr 1; ring
  haveI := Y.fin
  have hH : ((⋃ j, (A j 1 ∪ A j (-1))) \ {0}).Finite :=
    (finite_iUnion fun j => (hA j 1).union (hA j (-1))).subset sdiff_subset
  have h0 : (0:ℝ) ∉ (⋃ j, (A j 1 ∪ A j (-1))) \ {0} := fun h => h.2 rfl
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 (hH.isClosed.isOpen_compl.mem_nhds h0)
  have l1 := min_le_left δ e
  have l2 := min_le_right δ e
  refine ⟨min δ e, lt_min d0 he, by linarith, fun y y' t a b => h1 y y' t (by linarith) (by linarith),
    fun z y a b c => h2 z y (by linarith) (by linarith) (by linarith), ?_⟩
  intro y hy0 hy
  obtain ⟨m, hm⟩ := conv Y (Y.χ i (1 / 2, y))
  refine ⟨m, ?_, hm⟩
  by_contra hbm
  have hbm : Y.b m = 1 := by
    rcases Y.sgn m with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h2 hbm
    · exact h2
    · exact h2
  rcases stab Y m hbm _ hm with h | ⟨_, s, hs, t, h⟩
  · have := (h1 y y 1 (by linarith) (by linarith) (by rw [h, Y.pfix])).1
    norm_num at this
  · have h3 : y ∈ ball (0:ℝ) e := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
    refine hball h3 ⟨mem_iUnion.2 ⟨m, ?_⟩, hy0⟩
    rcases hs with rfl | rfl
    · left; exact ⟨by linarith, t, h⟩
    · right; exact ⟨by linarith, t, h⟩

lemma side (Y : Sys S) (i : Y.I) {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1 / 2) (h1 : P1 Y i δ)
    (h3 : P3 Y i δ) : ∃ m, Y.b m = -1 ∧ (∀ y, 0 < y → y < δ → Y.χ i (1 / 2, y) ∈ T Y m) ∧
      ∃ μ κ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ IsOpenEmbedding κ ∧ range μ = T Y m ∧
        range κ = T Y m \ (μ '' ray) ∧
        κ '' {z | z.1 < 0} = {x | ∃ y t, 0 < y ∧ y < δ / 2 ∧ x = Y.φ t (Y.χ i (1 / 2, y))} ∧
        ∀ P ∈ μ '' ray, P = Y.p m ∨ ∀ N ∈ 𝓝 P, ∀ ε > 0, ∃ y t, 0 < y ∧ y < ε ∧ y < δ ∧
          Y.φ t (Y.χ i (1 / 2, y)) ∈ N := by
  have habs : ∀ y ∈ Ioo 0 δ, |y| < δ := fun y hy => by rw [abs_of_pos hy.1]; exact hy.2
  have cs : ContinuousOn (fun y : ℝ => Y.χ i (1 / 2, y)) (Ioo 0 δ) :=
    (χcont Y i).comp (by fun_prop) (fun y hy => half_box (by linarith [habs y hy]))
  obtain ⟨m, hm, hx⟩ := h3 (δ / 2) (by positivity) (habs _ ⟨by linarith, by linarith⟩)
  have hT : ∀ y, 0 < y → y < δ → Y.χ i (1 / 2, y) ∈ T Y m := by
    have hpre : IsPreconnected ((fun y : ℝ => Y.χ i (1 / 2, y)) '' Ioo 0 δ) :=
      isPreconnected_Ioo.image _ cs
    have hV : IsOpen (⋃ m' : {m' : Y.I // Y.b m' = -1 ∧ m' ≠ m}, T Y m'.1) :=
      isOpen_iUnion fun m' => T_open Y m'.2.1
    have := hpre.subset_left_of_subset_union (T_open Y hm) hV (by
      rw [Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨m', hm'⟩ := mem_iUnion.1 hx2
      exact m'.2.2 (T_disj Y hm' hx1)) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨m', hm', hx'⟩ := h3 y hy.1.ne' (habs y hy)
      by_cases e : m' = m
      · left; rw [← e]; exact hx'
      · right; exact mem_iUnion.2 ⟨⟨m', hm', e⟩, hx'⟩)
      (Set.nonempty_of_mem (x := Y.χ i (1 / 2, δ / 2)) ⟨mem_image_of_mem (fun y : ℝ => Y.χ i (1 / 2, y))
        (⟨by linarith, by linarith⟩ : δ / 2 ∈ Ioo 0 δ), hx⟩)
    intro y h h'
    exact this (mem_image_of_mem (fun y : ℝ => Y.χ i (1 / 2, y)) (⟨h, h'⟩ : y ∈ Ioo 0 δ))
  refine ⟨m, hm, hT, ?_⟩
  obtain ⟨μ0, b1, b2, b3, b4⟩ := basin Y m (sink_a Y hm) hm
  let Z : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hZ : ∀ w : ℂ, Z w = (w.re, w.im) := fun w => rfl
  let μc : ℂ → S := fun w => μ0 (Z w)
  have c1 : IsOpenEmbedding μc := b1.comp Z.isOpenEmbedding
  have c2 : range μc = T Y m := by
    rw [T, ← b2]; exact Z.surjective.range_comp μ0
  have c3 : μc 0 = Y.p m := (congrArg μ0 (Prod.ext rfl rfl : Z 0 = 0)).trans b3
  have c4 : ∀ t w, Y.φ t (μc w) = μc (((Real.exp (-t) : ℝ) : ℂ) * w) := by
    intro t w; simp only [μc, b4]; congr 1; simp only [hZ, lin, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp
  let q : ℝ → ℂ := fun y => Function.invFun μc (Y.χ i (1 / 2, y))
  have hq : ∀ y ∈ Ioo 0 δ, μc (q y) = Y.χ i (1 / 2, y) := by
    intro y hy
    apply Function.invFun_eq
    have := hT y hy.1 hy.2
    rw [← c2] at this; exact this
  have qc : ContinuousOn q (Ioo 0 δ) := c1.isInducing.continuousOn_iff.2 (cs.congr hq)
  have hsc : ∀ l : ℝ, 0 < l → ∀ y ∈ Ioo 0 δ, μc (l * q y) = Y.φ (-Real.log l) (Y.χ i (1 / 2, y)) := by
    intro l hl y hy
    rw [← hq y hy, c4, neg_neg, Real.exp_log hl]
  obtain ⟨R, r1, κ0, k1, k2, k3, k4⟩ := planar d0 qc (by
    intro y hy h
    have h2 := hq y hy
    rw [h, c3] at h2
    have := (h1 y y 1 (habs y hy) (habs y hy) (by rw [← h2, Y.pfix])).1
    norm_num at this) (by
    intro y hy y' hy' l hl e
    have h2 := hsc l hl y' hy'
    rw [← e, hq y hy] at h2
    exact (h1 y' y _ (habs y' hy') (habs y hy) h2.symm).2.symm)
  have hray : (fun z => μc (R (Z.symm z))) '' ray = {x | ∃ r : ℝ, 0 ≤ r ∧ x = μc (r * R 1)} := by
    have h2 : ∀ r : ℝ, Z.symm (r, 0) = (r : ℂ) := by
      intro r; rw [Homeomorph.symm_apply_eq, hZ]; simp
    ext x; constructor
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      have hs : s = 0 := hs
      subst hs
      refine ⟨r, hr, ?_⟩
      simp only [h2]; rw [← r1, mul_one]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(r, 0), ⟨hr, rfl⟩, ?_⟩
      simp only [h2]; rw [← r1, mul_one]
  refine ⟨fun z => μc (R (Z.symm z)), μc ∘ κ0,
    c1.comp (R.isOpenEmbedding.comp Z.symm.isOpenEmbedding), c1.comp k1, ?_, ?_, ?_, ?_⟩
  · rw [← c2]; exact (R.surjective.comp Z.symm.surjective).range_comp μc
  · rw [range_comp, k2, hray, ← c2]
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, ?_⟩
      rintro ⟨r, hr, e⟩
      exact hw ⟨r, hr, c1.injective e⟩
    · rintro ⟨⟨w, rfl⟩, hw⟩
      refine ⟨w, ?_, rfl⟩
      rintro ⟨r, hr, rfl⟩
      exact hw ⟨r, hr, rfl⟩
  · rw [image_comp, k3]
    ext x; constructor
    · rintro ⟨_, ⟨l, hl, y, y0, y1, rfl⟩, rfl⟩
      exact ⟨y, _, y0, y1, hsc l hl y ⟨y0, by linarith⟩⟩
    · rintro ⟨y, t, y0, y1, rfl⟩
      refine ⟨_, ⟨Real.exp (-t), Real.exp_pos _, y, y0, y1, rfl⟩, ?_⟩
      rw [hsc _ (Real.exp_pos _) y ⟨y0, by linarith⟩, Real.log_exp, neg_neg]
  · rw [hray]
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.eq_or_lt with rfl | hr
    · left; rw [← c3]; simp
    · right; intro N hN ε hε
      have h2 : ContinuousAt (fun w : ℂ => μc (r * w)) (R 1) :=
        (c1.continuous.comp (by fun_prop : Continuous fun w : ℂ => (r:ℂ) * w)).continuousAt
      obtain ⟨y, y0, y1, y2, l, hl, h4⟩ := k4 _ (h2 hN) ε hε
      refine ⟨y, -Real.log (r * l), y0, y1, y2, ?_⟩
      rw [← hsc (r * l) (by positivity) y ⟨y0, y2⟩]
      have h4 : μc (r * (l * q y)) ∈ N := h4
      rw [Complex.ofReal_mul, mul_assoc]; exact h4
end cells

section edges
variable [CompactSpace S] [T2Space S]

lemma toSection (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) {x y : ℝ} (hx : 0 < x)
    (h : (x, y) ∈ box) (h' : |2 * x * y| < 1) :
    Y.φ (Real.log (2 * x)) (Y.χ i (x, y)) = Y.χ i (1 / 2, 2 * x * y) := by
  have e : lin (Y.a i) (Y.b i) (Real.log (2 * x)) (x, y) = (1 / 2, 2 * x * y) := by
    have h1 : Real.exp (Real.log (2 * x)) = 2 * x := Real.exp_log (by positivity)
    refine Prod.ext ?_ ?_
    · simp only [lin, ha, neg_mul, one_mul, Real.exp_neg, h1]; field_simp
    · simp only [lin, hb, one_mul, h1]
  rw [Y.χflow i _ _ h (by rw [e]; exact half_box h'), e]

def Face (Y : Sys S) (ν : ℝ × ℝ → S) (m : Y.I) (A : Set (ℝ × ℝ)) : Prop :=
  (∀ z ∈ A, ν z ∈ T Y m) ∧ ∃ μ κ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ IsOpenEmbedding κ ∧
    range μ = T Y m ∧ range κ = T Y m \ (μ '' ray) ∧ κ '' {z | z.1 < 0} = ν '' A ∧
    ∀ t, ν (0, t) ∉ closure (μ '' ray)

noncomputable def nu (Y : Sys S) (i : Y.I) (δ : ℝ) (z : ℝ × ℝ) : S :=
  Y.φ z.2 (Y.χ i (1 / 2, δ / 2 * ψ z.1))

lemma nu_small {δ : ℝ} (d0 : 0 < δ) (h : ℝ) : |δ / 2 * ψ h| < δ / 2 := by
  rw [abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
  nlinarith [ψlt h]

lemma nu_emb (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) {δ : ℝ} (d0 : 0 < δ)
    (d1 : δ < 1 / 2) (h1 : P1 Y i δ) : IsOpenEmbedding (nu Y i δ) := by
  have sm := nu_small d0
  refine emb Y ?_ ?_ ?_
  · have hc : Continuous fun z : ℝ × ℝ => Y.χ i (1 / 2, δ / 2 * ψ z.1) :=
      (χcont Y i).comp_continuous (by have := ψcont; fun_prop)
        (fun z => half_box (by linarith [sm z.1]))
    exact Y.cont.comp (continuous_snd.prodMk hc)
  · rintro ⟨h, t⟩ ⟨h', t'⟩ e
    have e : Y.φ t (Y.χ i (1 / 2, δ / 2 * ψ h)) = Y.φ t' (Y.χ i (1 / 2, δ / 2 * ψ h')) := e
    have e2 : Y.φ (-t' + t) (Y.χ i (1 / 2, δ / 2 * ψ h)) = Y.χ i (1 / 2, δ / 2 * ψ h') := by
      rw [Y.add, e, φneg]
    obtain ⟨e3, e4⟩ := h1 _ _ _ (by linarith [sm h]) (by linarith [sm h']) e2
    have e5 : ψ h = ψ h' := mul_left_cancel₀ (by positivity : δ / 2 ≠ 0) e4
    exact Prod.ext (by rw [← θψ h, e5, θψ]) (by show t = t'; linarith)
  · rintro ⟨h0, t0⟩
    let k : ℝ × ℝ → ℝ × ℝ := fun u => (θ (2 / δ * (2 * u.1 * u.2)), t0 - Real.log (2 * u.1))
    have hc0 : 2 / δ * (2 * (1 / 2) * (δ / 2 * ψ h0)) = ψ h0 := by field_simp
    have c1 : ContinuousAt (fun u : ℝ × ℝ => 2 / δ * (2 * u.1 * u.2)) (1 / 2, δ / 2 * ψ h0) := by fun_prop
    refine ⟨i, t0, (1 / 2, δ / 2 * ψ h0), k, half_box (by linarith [sm h0]), ?_, ?_, ?_⟩
    · simp only [k, hc0, θψ]; simp
    · refine ContinuousAt.prodMk ?_ ?_
      · exact ContinuousAt.comp (g := θ) (by simp only [hc0]; exact θcont (ψlt h0)) c1
      · refine continuousAt_const.sub (ContinuousAt.log (by fun_prop) ?_); norm_num
    · have a1 : ∀ᶠ u : ℝ × ℝ in 𝓝 ((1:ℝ) / 2, δ / 2 * ψ h0), 0 < u.1 :=
        continuousAt_fst.eventually (lt_mem_nhds (by norm_num))
      have a2 : ∀ᶠ u : ℝ × ℝ in 𝓝 ((1:ℝ) / 2, δ / 2 * ψ h0), |2 / δ * (2 * u.1 * u.2)| < 1 := by
        refine (continuous_abs.continuousAt.comp c1).eventually (gt_mem_nhds ?_)
        simp only [Function.comp, hc0]; exact ψlt h0
      filter_upwards [a1, a2, box_open.mem_nhds (half_box (by linarith [sm h0]))] with u u1 u2 u3
      have e1 : δ / 2 * ψ (θ (2 / δ * (2 * u.1 * u.2))) = 2 * u.1 * u.2 := by
        rw [ψθ u2]; field_simp
      have u4 : |2 * u.1 * u.2| < 1 := by
        rw [← e1]; linarith [sm (θ (2 / δ * (2 * u.1 * u.2)))]
      show Y.φ (t0 - Real.log (2 * u.1)) (Y.χ i (1 / 2, δ / 2 * ψ (θ (2 / δ * (2 * u.1 * u.2))))) = _
      rw [e1, ← toSection Y i ha hb u1 u3 u4, ← Y.add]; congr 1; ring

lemma face_of (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) {δ : ℝ} (d0 : 0 < δ)
    (d1 : δ < 1 / 2) (h1 : P1 Y i δ) (h3 : P3 Y i δ) (g : ℝ) (hg : g = 1 ∨ g = -1) :
    ∃ m, Y.b m = -1 ∧ Face Y (nu Y i δ) m {z | 0 < g * z.1} := by
  have ag : ∀ y, |g * y| = |y| := by intro y; rcases hg with rfl | rfl <;> simp
  have gg : ∀ y, g * (g * y) = y := by intro y; rcases hg with rfl | rfl <;> simp
  have ψg : ∀ h, g * ψ h = ψ (g * h) := by
    intro h; rcases hg with rfl | rfl
    · simp
    · rw [neg_one_mul, neg_one_mul, ψneg]
  let Y' := flip Y 1 g (Or.inl rfl) hg
  have eχ : ∀ y, Y'.χ i (1 / 2, y) = Y.χ i (1 / 2, g * y) := by
    intro y; show Y.χ i (1 * (1 / 2), g * y) = _; rw [one_mul]
  have h1' : P1 Y' i δ := by
    intro y y' t hy hy' h
    rw [eχ, eχ] at h
    obtain ⟨e1, e2⟩ := h1 (g * y) (g * y') t (by rwa [ag]) (by rwa [ag]) h
    exact ⟨e1, by rw [← gg y, e2, gg]⟩
  have h3' : P3 Y' i δ := by
    intro y hy hy'
    obtain ⟨m, hm, h⟩ := h3 (g * y) (by rcases hg with rfl | rfl <;> simpa using hy) (by rwa [ag])
    exact ⟨m, hm, by rw [eχ]; exact h⟩
  obtain ⟨m, hm, hT, μ, κ, k1, k2, k3, k4, k5, k6⟩ := side Y' i d0 d1 h1' h3'
  have sm := nu_small d0
  have hνe := nu_emb Y i ha hb d0 d1 h1
  have hν : ∀ z : ℝ × ℝ, 0 < g * z.1 → ∃ y, 0 < y ∧ y < δ / 2 ∧ nu Y i δ z = Y.φ z.2 (Y'.χ i (1 / 2, y)) := by
    intro z hz
    refine ⟨δ / 2 * ψ (g * z.1), mul_pos (by linarith) ((ψpos_iff _).2 hz),
      (le_abs_self _).trans_lt (sm _), ?_⟩
    rw [eχ, ← ψg, nu]; congr 3
    rw [mul_left_comm, gg]
  refine ⟨m, hm, ?_, μ, κ, k1, k2, k3, k4, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, y0, y1, e⟩ := hν z hz
    rw [e]; exact T_inv Y (hT y y0 (by linarith)) _
  · rw [k5]
    ext x; constructor
    · rintro ⟨y, t, y0, y1, rfl⟩
      have h2 : |2 / δ * y| < 1 := by
        rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one d0]; linarith
      have e1 : ψ (g * θ (2 / δ * y)) = g * (2 / δ * y) := by rw [← ψg, ψθ h2]
      refine ⟨(g * θ (2 / δ * y), t), ?_, ?_⟩
      · show 0 < g * (g * θ (2 / δ * y))
        rw [gg, ← ψpos_iff, ψθ h2]; positivity
      · show Y.φ t (Y.χ i (1 / 2, δ / 2 * ψ (g * θ (2 / δ * y)))) = Y.φ t (Y'.χ i (1 / 2, y))
        rw [e1, eχ]; congr 3; field_simp
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, y0, y1, e⟩ := hν z hz
      exact ⟨y, z.2, y0, y1, e⟩
  · intro t ht
    obtain ⟨P, ⟨⟨h', t'⟩, e⟩, hP⟩ := mem_closure_iff.1 ht _ hνe.isOpen_range ⟨_, rfl⟩
    have hPT : P ∈ T Y m := by
      obtain ⟨w, _, hw⟩ := hP
      rw [← hw]; exact k3 ▸ mem_range_self w
    have hfix : ∀ j, P ≠ Y.p j := by
      rintro j rfl
      have h4 : nu Y i δ (h', t' + 1) = nu Y i δ (h', t') := by
        have : nu Y i δ (h', t' + 1) = Y.φ 1 (nu Y i δ (h', t')) := by
          simp only [nu]; rw [← Y.add, add_comm]
        rw [this, e, Y.pfix]
      have := congrArg Prod.snd (hνe.injective h4)
      simp at this
    have hh : h' ≠ 0 := by
      rintro rfl
      have h4 : Y.χ i (1 / 2, 0) ∈ T Y m := by
        have h5 := T_inv Y hPT (-t')
        rw [← e] at h5
        simpa only [nu, φneg, ψ0, mul_zero] using h5
      have h5 := T_disj Y (axis Y i ha 1 (Or.inl rfl)).1 h4
      have h6 : Y.b m = -1 := hm
      rw [← h5, hb] at h6; norm_num at h6
    have hψ : 0 < |ψ h'| := by
      rw [abs_pos]; intro h0; apply hh; rw [← θψ h', h0]; simp [θ]
    rcases k6 P hP with h4 | h4
    · exact hfix m h4
    · have hN : nu Y i δ '' {z | |ψ h'| / 2 < |ψ z.1|} ∈ 𝓝 P := by
        refine (hνe.isOpenMap _ ?_).mem_nhds ⟨(h', t'), ?_, e⟩
        · exact isOpen_lt continuous_const (ψcont.comp continuous_fst).abs
        · show |ψ h'| / 2 < |ψ h'|; linarith
      obtain ⟨y, s, y0, y1, y2, ⟨h'', t''⟩, h5, h6⟩ := h4 _ hN (δ / 2 * (|ψ h'| / 2)) (by positivity)
      have h6 : Y.φ t'' (Y.χ i (1 / 2, δ / 2 * ψ h'')) = Y.φ s (Y'.χ i (1 / 2, y)) := h6
      rw [eχ] at h6
      have h7 : Y.φ (-s + t'') (Y.χ i (1 / 2, δ / 2 * ψ h'')) = Y.χ i (1 / 2, g * y) := by
        rw [Y.add, h6, φneg]
      have h8 := (h1 _ _ _ (by linarith [sm h'']) (by rwa [ag, abs_of_pos y0]) h7).2
      have h9 := congrArg abs h8
      rw [ag, abs_mul, abs_of_pos (by linarith : 0 < δ / 2), abs_of_pos y0] at h9
      have h5 : |ψ h'| / 2 < |ψ h''| := h5
      nlinarith

lemma edge (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) :
    ∃ (ν : ℝ × ℝ → S) (r : ℝ) (mp mn : Y.I), 0 < r ∧ IsOpenEmbedding ν ∧
      (∀ h t, ν (h, t) = Y.φ t (ν (h, 0))) ∧ ν (0, 0) = Y.χ i (1 / 2, 0) ∧
      (∀ h, |h| ≤ 1 / 2 → |r * h| < 1 ∧ ν (h, 0) = Y.χ i (1 / 2, r * h)) ∧
      Y.b mp = -1 ∧ Y.b mn = -1 ∧ Face Y ν mp {z | 0 < z.1} ∧ Face Y ν mn {z | z.1 < 0} := by
  obtain ⟨δ, d0, d1, h1, h2, h3⟩ := good Y i ha hb
  obtain ⟨mp, p1, p2⟩ := face_of Y i ha hb d0 d1 h1 h3 1 (Or.inl rfl)
  obtain ⟨mn, n1, n2⟩ := face_of Y i ha hb d0 d1 h1 h3 (-1) (Or.inr rfl)
  refine ⟨nu Y i δ, δ / 2, mp, mn, by linarith, nu_emb Y i ha hb d0 d1 h1, ?_, ?_, ?_, p1, n1, ?_, ?_⟩
  · intro h t; simp [nu, Y.zero]
  · simp [nu, Y.zero, ψ0]
  · intro h hh
    have := nu_small d0 h
    rw [ψsmall hh] at this
    exact ⟨by linarith, by simp [nu, Y.zero, ψsmall hh]⟩
  · simpa using p2
  · simpa using n2

noncomputable def ρ (u : ℝ) : ℝ := u / max 1 (1 - u)
noncomputable def ρi (x : ℝ) : ℝ := x / min 1 (1 + x)

lemma ρpos (u : ℝ) : 0 < max 1 (1 - u) := lt_of_lt_of_le one_pos (le_max_left _ _)
lemma ρcont : Continuous ρ := by
  unfold ρ; exact continuous_id.div (by fun_prop) (fun h => (ρpos h).ne')
lemma ρgt (u : ℝ) : -1 < ρ u := by
  rw [ρ, lt_div_iff₀ (ρpos u)]; linarith [le_max_right 1 (1 - u)]
lemma ρnn {u : ℝ} (h : 0 ≤ u) : ρ u = u := by rw [ρ, max_eq_left (by linarith), div_one]
lemma ρicont {x : ℝ} (hx : -1 < x) : ContinuousAt ρi x := by
  unfold ρi
  exact continuousAt_id.div (by fun_prop) (ne_of_gt (lt_min one_pos (by linarith)))
lemma ρiρ (u : ℝ) : ρi (ρ u) = u := by
  by_cases h : 0 ≤ u
  · rw [ρnn h, ρi, min_eq_left (by linarith), div_one]
  · push Not at h
    have h1 : 0 < 1 - u := by linarith
    have e : ρ u = u / (1 - u) := by rw [ρ, max_eq_right (by linarith)]
    have e2 : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp; ring
    rw [e, ρi, e2, min_eq_right (by rw [div_le_one h1]; linarith)]; field_simp
lemma ρρi {x : ℝ} (hx : -1 < x) : ρ (ρi x) = x := by
  by_cases h : 0 ≤ x
  · rw [ρi, min_eq_left (by linarith), div_one, ρnn h]
  · push Not at h
    have h1 : 0 < 1 + x := by linarith
    have e : ρi x = x / (1 + x) := by rw [ρi, min_eq_right (by linarith)]
    have e2 : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
    rw [e, ρ, e2, max_eq_right (by rw [le_div_iff₀ h1]; linarith)]; field_simp

lemma half (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) :
    ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = Y.p i ∧
      μ '' ray = insert (Y.p i) (range fun t => Y.φ t (Y.χ i (1 / 2, 0))) := by
  obtain ⟨δ, d0, d1, h1, h2⟩ := sect Y i ha hb
  let W : ℝ → ℝ := fun x => max 1 (2 * x)
  have W1 : ∀ x, 1 ≤ W x := fun x => le_max_left _ _
  have W0 : ∀ x, 0 < W x := fun x => one_pos.trans_le (W1 x)
  have Wc : Continuous W := by fun_prop
  have Wle : ∀ x, x ≤ 1 / 2 → W x = 1 := fun x hx => max_eq_left (by linarith)
  have Wge : ∀ x, 1 / 2 ≤ x → W x = 2 * x := fun x hx => max_eq_right (by linarith)
  have sm : ∀ v, |δ * ψ v| < δ := by
    intro v; rw [abs_mul, abs_of_pos d0]; nlinarith [ψlt v]
  have Xgt : ∀ u, -δ < δ * ρ u := fun u => by nlinarith [ρgt u]
  have hbx : ∀ x y : ℝ, -δ < x → |y| < δ → (x / W x, y) ∈ box := by
    intro x y hx hy
    rw [mem_box]; refine ⟨?_, by simp only; linarith⟩
    simp only [abs_div, abs_of_pos (W0 x)]
    rw [div_lt_one (W0 x), abs_lt]
    constructor
    · linarith [W1 x]
    · by_cases h : x ≤ 1 / 2
      · linarith [W1 x]
      · push Not at h; rw [Wge x h.le]; linarith
  let M : ℝ → ℝ → S := fun x y => Y.φ (-Real.log (W x)) (Y.χ i (x / W x, y))
  have Mle : ∀ x y, x ≤ 1 / 2 → M x y = Y.χ i (x, y) := by
    intro x y hx; simp only [M, Wle x hx, Real.log_one, neg_zero, Y.zero, div_one]
  have Mge : ∀ x y, 1 / 2 ≤ x → M x y = Y.φ (-Real.log (2 * x)) (Y.χ i (1 / 2, y)) := by
    intro x y hx
    have : x / (2 * x) = 1 / 2 := by have : x ≠ 0 := by linarith
                                     field_simp
    simp only [M, Wge x hx, this]
  have M0 : ∀ x, 0 < x → M x 0 = Y.φ (-Real.log (2 * x)) (Y.χ i (1 / 2, 0)) := by
    intro x hx
    by_cases h : 1 / 2 ≤ x
    · exact Mge x 0 h
    · push Not at h
      rw [Mle x 0 h.le]
      have := toSection Y i ha hb (y := 0) hx (by
        rw [mem_box]; simp only [abs_of_pos hx, abs_zero]; constructor <;> linarith) (by simp)
      rw [mul_zero] at this
      rw [← this, φneg]
  have mixed : ∀ x x' y y' : ℝ, -δ < x → |y| < δ → |y'| < δ → x ≤ 1 / 2 → 1 / 2 < x' →
      M x y = M x' y' → False := by
    intro x x' y y' hx hy hy' hx1 hx' h
    rw [Mle x y hx1, Mge x' y' hx'.le] at h
    have hl : 0 < Real.log (2 * x') := Real.log_pos (by linarith)
    by_cases h0 : x ≤ 0
    · have h3 := h2 (x, y) y' (by simp only [abs_lt]; constructor <;> linarith) hy hy'
      have h4 := fanti Y (Y.χ i (1 / 2, y')) (by linarith : -Real.log (2 * x') ≤ 0)
      rw [Y.zero, ← h] at h4
      linarith
    · push Not at h0
      have h5 : |2 * x * y| < δ := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * x)]; nlinarith [abs_nonneg y]
      have h3 := toSection Y i ha hb (y := y) h0 (by
        rw [mem_box]; simp only [abs_of_pos h0]; constructor <;> linarith) (by linarith)
      rw [h, ← Y.add] at h3
      have h4 := (h1 _ _ _ hy' h5 h3).1
      have : Real.log (2 * x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
  have Minj : ∀ x x' y y' : ℝ, -δ < x → -δ < x' → |y| < δ → |y'| < δ → M x y = M x' y' →
      x = x' ∧ y = y' := by
    intro x x' y y' hx hx' hy hy' h
    by_cases h3 : x ≤ 1 / 2 <;> by_cases h4 : x' ≤ 1 / 2
    · have b1 := hbx x y hx hy
      have b2 := hbx x' y' hx' hy'
      rw [Wle x h3, div_one] at b1
      rw [Wle x' h4, div_one] at b2
      rw [Mle x y h3, Mle x' y' h4] at h
      exact Prod.ext_iff.1 (χinj Y i b1 b2 h)
    · exact (mixed x x' y y' hx hy hy' h3 (by linarith) h).elim
    · exact (mixed x' x y' y hx' hy' hy h4 (by linarith) h.symm).elim
    · push Not at h3 h4
      rw [Mge x y h3.le, Mge x' y' h4.le] at h
      have h5 : Y.φ (Real.log (2 * x') + -Real.log (2 * x)) (Y.χ i (1 / 2, y)) = Y.χ i (1 / 2, y') := by
        rw [Y.add, h, φneg']
      obtain ⟨e1, e2⟩ := h1 _ _ _ hy hy' h5
      have e3 : Real.log (2 * x) = Real.log (2 * x') := by linarith
      have := Real.log_injOn_pos (show (0:ℝ) < 2 * x by linarith) (show (0:ℝ) < 2 * x' by linarith) e3
      exact ⟨by linarith, e2⟩
  have Xc : Continuous fun u => δ * ρ u := continuous_const.mul ρcont
  refine ⟨fun z => M (δ * ρ z.1) (δ * ψ z.2), emb Y ?_ ?_ ?_, ?_, ?_⟩
  · have w1 : Continuous fun z : ℝ × ℝ => W (δ * ρ z.1) := Wc.comp (Xc.comp continuous_fst)
    have hc : Continuous fun z : ℝ × ℝ => Y.χ i (δ * ρ z.1 / W (δ * ρ z.1), δ * ψ z.2) :=
      (χcont Y i).comp_continuous (((Xc.comp continuous_fst).div w1 (fun z => (W0 _).ne')).prodMk
        (continuous_const.mul (ψcont.comp continuous_snd))) (fun z => hbx _ _ (Xgt _) (sm _))
    exact Y.cont.comp ((w1.log (fun z => (W0 _).ne')).neg.prodMk hc)
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨e1, e2⟩ := Minj _ _ _ _ (Xgt u) (Xgt u') (sm v) (sm v') h
    have e1 := mul_left_cancel₀ d0.ne' e1
    have e2 := mul_left_cancel₀ d0.ne' e2
    exact Prod.ext (by show u = u'; rw [← ρiρ u, e1, ρiρ]) (by show v = v'; rw [← θψ v, e2, θψ])
  · rintro ⟨u0, v0⟩
    set x0 := δ * ρ u0 with hx0
    set w := W x0 with hw
    have w0 : 0 < w := W0 x0
    let k : ℝ × ℝ → ℝ × ℝ := fun p => (ρi (p.1 * w / δ), θ (p.2 * W (p.1 * w) / (w * δ)))
    have e1 : x0 / w * w / δ = ρ u0 := by rw [hx0]; field_simp
    have e0 : x0 / w * w = x0 := by field_simp
    have e2 : δ * ψ v0 * W (x0 / w * w) / (w * δ) = ψ v0 := by rw [e0, ← hw]; field_simp
    have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1 * w / δ) (x0 / w, δ * ψ v0) := by fun_prop
    have c2 : ContinuousAt (fun p : ℝ × ℝ => p.2 * W (p.1 * w) / (w * δ)) (x0 / w, δ * ψ v0) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 * W (p.1 * w) / (w * δ)).continuousAt
    have cb : (x0 / w, δ * ψ v0) ∈ box := hbx _ _ (Xgt _) (sm _)
    refine ⟨i, -Real.log w, (x0 / w, δ * ψ v0), k, cb, ?_, ?_, ?_⟩
    · simp only [k, e1, e2, ρiρ, θψ]
    · refine ContinuousAt.prodMk ?_ ?_
      · exact ContinuousAt.comp (g := ρi) (by simp only [e1]; exact ρicont (ρgt u0)) c1
      · exact ContinuousAt.comp (g := θ) (by simp only [e2]; exact θcont (ψlt v0)) c2
    · have a1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0 / w, δ * ψ v0), -1 < p.1 * w / δ := by
        refine c1.eventually (lt_mem_nhds ?_); simp only [e1]; exact ρgt u0
      have a2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0 / w, δ * ψ v0), |p.2 * W (p.1 * w) / (w * δ)| < 1 := by
        refine (continuous_abs.continuousAt.comp c2).eventually (gt_mem_nhds ?_)
        simp only [Function.comp, e2]; exact ψlt v0
      filter_upwards [a1, a2, box_open.mem_nhds cb] with p p1 p2 p3
      have f1 : δ * ρ (ρi (p.1 * w / δ)) = p.1 * w := by rw [ρρi p1]; field_simp
      have f2 : δ * ψ (θ (p.2 * W (p.1 * w) / (w * δ))) = p.2 * W (p.1 * w) / w := by
        rw [ψθ p2]; field_simp
      have p4 : |p.2 * W (p.1 * w) / w| < δ := by rw [← f2]; exact sm _
      have p5 : -δ < p.1 * w := by rw [← f1]; exact Xgt _
      have b2 := hbx _ _ p5 p4
      show M (δ * ρ (ρi (p.1 * w / δ))) (δ * ψ (θ (p.2 * W (p.1 * w) / (w * δ)))) = _
      rw [f1, f2]
      have g1 : lin (Y.a i) (Y.b i) (Real.log w) (p.1 * w, p.2 / w) = p := by
        refine Prod.ext ?_ ?_
        · simp only [lin, ha, neg_mul, one_mul, Real.exp_neg, Real.exp_log w0]; field_simp
        · simp only [lin, hb, one_mul, Real.exp_log w0]; field_simp
      have g2 : lin (Y.a i) (Y.b i) (Real.log (W (p.1 * w))) (p.1 * w, p.2 / w) =
          (p.1 * w / W (p.1 * w), p.2 * W (p.1 * w) / w) := by
        have := W0 (p.1 * w)
        refine Prod.ext ?_ ?_
        · simp only [lin, ha, neg_mul, one_mul, Real.exp_neg, Real.exp_log this]; field_simp
        · simp only [lin, hb, one_mul, Real.exp_log this]; field_simp
      have := χf Y i (z := (p.1 * w, p.2 / w)) (s := Real.log (W (p.1 * w))) (t := Real.log w)
        (by rw [g2]; exact b2) (by rw [g1]; exact p3)
      rw [g1, g2] at this
      exact this
  · show M (δ * ρ 0) (δ * ψ 0) = _
    rw [ρnn le_rfl, ψ0, mul_zero, Mle 0 0 (by norm_num)]; exact Y.χ0 i
  · ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hv : v = 0 := hv
      have hu2 : 0 ≤ u := hu
      subst hv
      simp only [ψ0, mul_zero, ρnn hu2]
      rcases hu2.eq_or_lt with rfl | hu3
      · left; rw [mul_zero, Mle 0 0 (by norm_num)]; exact Y.χ0 i
      · right; exact ⟨_, (M0 _ (by positivity)).symm⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · refine ⟨(0, 0), ⟨le_refl (0:ℝ), rfl⟩, ?_⟩
        simp only [ρnn le_rfl, ψ0, mul_zero]
        rw [Mle 0 0 (by norm_num)]; exact Y.χ0 i
      · have hp : 0 < Real.exp (-t) / (2 * δ) := by positivity
        refine ⟨(Real.exp (-t) / (2 * δ), 0), ⟨hp.le, rfl⟩, ?_⟩
        simp only [ρnn hp.le, ψ0, mul_zero]
        rw [M0 _ (by positivity)]
        have : 2 * (δ * (Real.exp (-t) / (2 * δ))) = Real.exp (-t) := by field_simp
        rw [this, Real.log_exp, neg_neg]

lemma ray_of (Y : Sys S) {x : S} {i : Y.I} (h : x ∈ T Y i) (hx : x ≠ Y.p i) :
    ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = Y.p i ∧
      μ '' ray = insert (Y.p i) (range fun t => Y.φ t x) := by
  rcases Y.sgn i with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨μ0, b1, b2, b3, b4⟩ := basin Y i ha hb
    let Z : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
    have hZ : ∀ w : ℂ, Z w = (w.re, w.im) := fun w => rfl
    have hZ2 : ∀ r : ℝ, Z.symm (r, 0) = (r : ℂ) := by
      intro r; rw [Homeomorph.symm_apply_eq, hZ]; simp
    have hx' : x ∈ range μ0 := by rw [b2]; exact h
    obtain ⟨z, rfl⟩ := hx'
    have hq : Z.symm z ≠ 0 := by
      intro h0
      have : z = 0 := by rw [Homeomorph.symm_apply_eq] at h0; rw [h0]; rfl
      exact hx (by rw [this, b3])
    have hr : ∀ r : ℝ, Z (Z.symm z * r) = (r * z.1, r * z.2) := by
      intro r
      have : z = Z (Z.symm z) := (Z.apply_symm_apply z).symm
      conv_rhs => rw [this]
      simp only [hZ, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
      exact Prod.ext (mul_comm _ _) (mul_comm _ _)
    let H : ℝ × ℝ ≃ₜ ℝ × ℝ := (Z.symm.trans (Homeomorph.mulLeft₀ _ hq)).trans Z
    have hH : ∀ r : ℝ, H (r, 0) = (r * z.1, r * z.2) := by
      intro r; show Z (Z.symm z * Z.symm (r, 0)) = _; rw [hZ2, hr]
    have hH0 : H 0 = 0 := by
      have := hH 0
      simp only [zero_mul] at this
      exact this
    refine ⟨μ0 ∘ H, b1.comp H.isOpenEmbedding, by simp only [Function.comp, hH0, b3], ?_⟩
    ext y; constructor
    · rintro ⟨⟨r, s⟩, ⟨hr1, hs⟩, rfl⟩
      have hs : s = 0 := hs
      have hr2 : 0 ≤ r := hr1
      subst hs
      simp only [Function.comp, hH]
      rcases hr2.eq_or_lt with rfl | hr3
      · left; rw [← b3]; congr 1; simp
      · right; refine ⟨-Real.log r, ?_⟩
        simp only [b4, lin]; congr 1; simp [Real.exp_log hr3]
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ⟨0, ⟨le_refl (0:ℝ), rfl⟩, by simp only [Function.comp, hH0, b3]⟩
      · refine ⟨(Real.exp (-t), 0), ⟨(Real.exp_pos _).le, rfl⟩, ?_⟩
        simp only [Function.comp, hH, b4, lin]; congr 1; simp
  · rcases stab Y i hb x h with h1 | ⟨h1, _⟩
    · exact absurd h1 hx
    · rw [ha] at h1; norm_num at h1
  · rcases stab Y i hb x h with h1 | ⟨_, s, hs, t, rfl⟩
    · exact absurd h1 hx
    · obtain ⟨μ, m1, m2, m3⟩ := half (flip Y s 1 hs (Or.inl rfl)) i ha hb
      refine ⟨μ, m1, m2, m3.trans ?_⟩
      have e : (flip Y s 1 hs (Or.inl rfl)).χ i (1 / 2, 0) = Y.χ i (s / 2, 0) := by
        show Y.χ i (s * (1 / 2), 1 * 0) = _; congr 2 <;> ring
      rw [e]
      congr 1
      ext y; constructor
      · rintro ⟨r, rfl⟩
        refine ⟨r - t, ?_⟩
        show Y.φ (r - t) (Y.φ t _) = Y.φ r _
        rw [← Y.add]; congr 1; ring
      · rintro ⟨r, rfl⟩
        refine ⟨r + t, ?_⟩
        show Y.φ (r + t) _ = Y.φ r (Y.φ t _)
        rw [Y.add]

lemma vch (Y : Sys S) (i : Y.I) : ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = Y.p i := by
  have hb : ∀ z : ℝ × ℝ, (ψ z.1, ψ z.2) ∈ box := fun z => mem_box.2 ⟨ψlt _, ψlt _⟩
  refine ⟨fun z => Y.χ i (ψ z.1, ψ z.2), emb Y ?_ ?_ ?_, ?_⟩
  · exact (χcont Y i).comp_continuous (by have := ψcont; fun_prop) hb
  · intro z w h
    have := Prod.ext_iff.1 (χinj Y i (hb z) (hb w) h)
    have t1 : ψ z.1 = ψ w.1 := this.1
    have t2 : ψ z.2 = ψ w.2 := this.2
    exact Prod.ext (by rw [← θψ z.1, t1, θψ]) (by rw [← θψ z.2, t2, θψ])
  · intro z
    refine ⟨i, 0, _, fun u => (θ u.1, θ u.2), hb z, by simp only [θψ], ?_, ?_⟩
    · exact ContinuousAt.prodMk (ContinuousAt.comp (g := θ) (θcont (ψlt _)) continuousAt_fst)
        (ContinuousAt.comp (g := θ) (θcont (ψlt _)) continuousAt_snd)
    · filter_upwards [box_open.mem_nhds (hb z)] with u hu
      rw [mem_box] at hu
      simp only [ψθ hu.1, ψθ hu.2, Y.zero]
  · simp only [Prod.fst_zero, Prod.snd_zero, ψ0]; exact Y.χ0 i
end edges

section final
variable [CompactSpace S] [T2Space S]

lemma edge' (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) (hb : Y.b i = 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ (ν : ℝ × ℝ → S) (r : ℝ) (mp mn : Y.I), 0 < r ∧ IsOpenEmbedding ν ∧
      (∀ h t, ν (h, t) = Y.φ t (ν (h, 0))) ∧ ν (0, 0) = Y.χ i (s / 2, 0) ∧
      (∀ h, |h| ≤ 1 / 2 → |r * h| < 1 ∧ ν (h, 0) = Y.χ i (s / 2, r * h)) ∧
      Y.b mp = -1 ∧ Y.b mn = -1 ∧ Face Y ν mp {z | 0 < z.1} ∧ Face Y ν mn {z | z.1 < 0} := by
  obtain ⟨ν, r, mp, mn, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := edge (flip Y s 1 hs (Or.inl rfl)) i ha hb
  have e : ∀ y, (flip Y s 1 hs (Or.inl rfl)).χ i (1 / 2, y) = Y.χ i (s / 2, y) := by
    intro y; show Y.χ i (s * (1 / 2), 1 * y) = _; congr 2 <;> ring
  exact ⟨ν, r, mp, mn, h1, h2, h3, h4.trans (e 0),
    fun h hh => ⟨(h5 h hh).1, (h5 h hh).2.trans (e _)⟩, h6, h7, h8, h9⟩

lemma alpha (Y : Sys S) (x : S) (hx : ∀ j, x ≠ Y.p j) : ∃ i, Y.b i = 1 ∧
    Tendsto (fun t => Y.φ t x) atBot (𝓝 (Y.p i)) ∧
    ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ 0 = Y.p i ∧
      μ '' ray = insert (Y.p i) (range fun t => Y.φ t x) := by
  obtain ⟨i, hi⟩ := conv (rev Y) x
  have hi' : Tendsto (fun t => Y.φ (-t) x) atTop (𝓝 (Y.p i)) := hi
  refine ⟨i, ?_, ?_, ?_⟩
  · by_contra hb
    have hb : Y.b i = -1 := by
      rcases Y.sgn i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact absurd h2 hb
      · exact absurd h2 hb
    have ha := sink_a Y hb
    have h1 : (rev Y).b i = 1 := by show -Y.a i = 1; rw [ha]; norm_num
    rcases stab (rev Y) i h1 x hi with h | ⟨h, _⟩
    · exact hx i h
    · have h : -Y.b i = -1 := h
      rw [hb] at h; norm_num at h
  · have := hi'.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this
  · obtain ⟨μ, h1, h2, h3⟩ := ray_of (rev Y) hi (hx i)
    refine ⟨μ, h1, h2, h3.trans ?_⟩
    show insert (Y.p i) (range fun t => Y.φ (-t) x) = _
    congr 1
    ext y; constructor
    · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨-t, by simp only [neg_neg]⟩

lemma orb_sep (Y : Sys S) (i : Y.I) (ha : Y.a i = -1) {s s' : ℝ} (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) {τ : ℝ} (h : Y.χ i (s / 2, 0) = Y.φ τ (Y.χ i (s' / 2, 0))) : s = s' := by
  have hbx : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ l : ℝ, 0 < l → l ≤ 1 → (l * (s / 2), (0:ℝ)) ∈ box := by
    intro s hs l l0 l1
    rw [mem_box]; simp only [abs_mul, abs_of_pos l0, abs_zero]
    have : |s / 2| = 1 / 2 := by rcases hs with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
    rw [this]; constructor <;> linarith
  have key : ∀ s s' τ : ℝ, (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) → 0 ≤ τ →
      Y.χ i (s / 2, 0) = Y.φ τ (Y.χ i (s' / 2, 0)) → s = s' := by
    intro s s' τ hs hs' hτ h
    have b1 := hbx s hs 1 one_pos le_rfl
    have b2 := hbx s' hs' 1 one_pos le_rfl
    rw [one_mul] at b1 b2
    have b3 := hbx s' hs' (Real.exp (-τ)) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith))
    have e : lin (Y.a i) (Y.b i) τ (s' / 2, 0) = (Real.exp (-τ) * (s' / 2), 0) := by simp [lin, ha]
    rw [Y.χflow i _ τ b2 (by rw [e]; exact b3), e] at h
    have h2 : s / 2 = Real.exp (-τ) * (s' / 2) := congrArg Prod.fst (χinj Y i b1 b3 h)
    have h3 := Real.exp_pos (-τ)
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  rcases le_total 0 τ with h1 | h1
  · exact key s s' τ hs hs' h1 h
  · exact (key s' s (-τ) hs' hs (by linarith) (by rw [h, φneg])).symm
end final

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1
lemma sg_or (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]
lemma sg_inj {b b' : Bool} (h : sg b = sg b') : b = b' := by
  cases b <;> cases b' <;> simp [sg] at h ⊢ <;> norm_num at h

theorem C2 (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (Y : Sys S) : ∃ K : Cells S, ∀ e : K.O, ∃ i, ∃ s r ε : ℝ, (s = 1 ∨ s = -1) ∧ 0 < r ∧ 0 < ε ∧
      (∀ t, |t| < ε → (s * Real.exp (-t) / 2, (0:ℝ)) ∈ box ∧ (s / 2, r * t) ∈ box ∧
        K.ν e (0, t) = Y.χ i (s * Real.exp (-t) / 2, 0) ∧ K.ν e (t, 0) = Y.χ i (s / 2, r * t)) := by
  haveI := Y.fin
  let O := {i : Y.I // Y.a i = -1 ∧ Y.b i = 1} × Bool
  choose ν r mp mn hr hν hfl h00 hloc hmp hmn Fp Fn using
    fun e : O => edge' Y e.1.1 e.1.2.1 e.1.2.2 (sg e.2) (sg_or e.2)
  have hx : ∀ e : O, ∀ t, ν e (0, t) = Y.φ t (Y.χ e.1.1 (sg e.2 / 2, 0)) := by
    intro e t; rw [hfl, h00]
  have hT : ∀ e : O, Y.χ e.1.1 (sg e.2 / 2, 0) ∈ T Y e.1.1 := fun e =>
    (axis Y e.1.1 e.1.2.1 _ (sg_or e.2)).1
  have hne : ∀ e : O, ∀ j, Y.χ e.1.1 (sg e.2 / 2, 0) ≠ Y.p j := by
    intro e j h
    have h1 := hT e
    rw [h] at h1
    have := T_fix Y h1
    subst this
    exact (axis Y e.1.1 e.1.2.1 _ (sg_or e.2)).2 h
  choose al hal1 hal2 hal3 using fun e : O => alpha Y _ (hne e)
  have hfun : ∀ e : O, (fun t => ν e (0, t)) = fun t => Y.φ t (Y.χ e.1.1 (sg e.2 / 2, 0)) :=
    fun e => funext (hx e)
  have bne : ∀ {i j : Y.I}, Y.b i = 1 → Y.b j = -1 → i ≠ j := by
    rintro i j h1 h2 rfl; rw [h1] at h2; norm_num at h2
  let K : Cells S :=
    { V := {i : Y.I // Y.b i = 1}
      O := O
      M := {i : Y.I // Y.b i = -1}
      finV := inferInstance
      finO := inferInstance
      finM := inferInstance
      v := fun i => Y.p i.1
      vinj := fun i j h => Subtype.ext (Y.pinj h)
      T := fun m => T Y m.1
      Tdisj := fun m m' x h h' => Subtype.ext (T_disj Y h h')
      Tchart := fun m => by
        obtain ⟨μ, h1, h2, _⟩ := basin Y m.1 (sink_a Y m.2) m.2
        exact ⟨μ, h1, h2⟩
      ν := ν
      νemb := hν
      mp := fun e => ⟨mp e, hmp e⟩
      mn := fun e => ⟨mn e, hmn e⟩
      νpos := fun e h t hh => (Fp e).1 (h, t) hh
      νneg := fun e h t hh => (Fn e).1 (h, t) hh
      cover := by
        intro x
        obtain ⟨i, hi⟩ := conv Y x
        by_cases hb : Y.b i = -1
        · exact Or.inr (Or.inr ⟨⟨i, hb⟩, hi⟩)
        have hb : Y.b i = 1 := by
          rcases Y.sgn i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2 hb
          · exact h2
          · exact h2
        rcases stab Y i hb x hi with h | ⟨ha, s, hs, t, h⟩
        · exact Or.inl ⟨⟨i, hb⟩, h.symm⟩
        · right; left
          have : ∃ b, sg b = s := by
            rcases hs with rfl | rfl
            · exact ⟨true, by simp [sg]⟩
            · exact ⟨false, by simp [sg]⟩
          obtain ⟨b, rfl⟩ := this
          exact ⟨(⟨i, ha, hb⟩, b), t, by rw [hx, h]⟩
      vT := fun i m h => bne i.2 m.2 (T_fix Y h)
      vO := by
        intro i e t h
        rw [hx] at h
        refine hne e i.1 ?_
        rw [← φneg Y t (Y.χ e.1.1 (sg e.2 / 2, 0)), ← h, Y.pfix]
      OT := by
        intro e t m h
        rw [hx] at h
        exact bne e.1.2.2 m.2 (T_disj Y (T_inv Y (hT e) t) h)
      OO := by
        rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨i', hi'⟩, b'⟩ t t' h
        rw [hx, hx] at h
        have h1 : i = i' := T_disj Y (T_inv Y (hT (⟨i, hi⟩, b)) t)
          (by rw [h]; exact T_inv Y (hT (⟨i', hi'⟩, b')) t')
        subst h1
        have h2 : sg b = sg b' := orb_sep Y i hi.1 (sg_or b) (sg_or b') (τ := -t + t') (by
          rw [Y.add]; exact (by rw [← h, φneg]))
        rw [sg_inj h2]
      facepos := fun e => (Fp e).2
      faceneg := fun e => (Fn e).2
      a := fun e => ⟨al e, hal1 e⟩
      b := fun e => ⟨e.1.1, e.1.2.2⟩
      lima := fun e => by simp only [hfun]; exact hal2 e
      limb := fun e => by simp only [hfun]; exact hT e
      raya := fun e => by simp only [hfun]; exact hal3 e
      rayb := fun e => by simp only [hfun]; exact ray_of Y (hT e) (hne e _)
      vchart := fun i => vch Y i.1 }
  refine ⟨K, fun e => ⟨e.1.1, sg e.2, r e, 1 / 2, sg_or e.2, hr e, by norm_num, ?_⟩⟩
  intro t ht
  have hs : |sg e.2| = 1 := by rcases sg_or e.2 with h | h <;> rw [h] <;> norm_num
  have ht' := abs_lt.1 ht
  have hexp : Real.exp (-t) < 2 := by
    have h1 : Real.exp (-t) < Real.exp (1 / 2) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (1 / 2)
    nlinarith
  have b1 : (sg e.2 * Real.exp (-t) / 2, (0:ℝ)) ∈ box := by
    rw [mem_box]; simp only [abs_div, abs_mul, hs, abs_of_pos (Real.exp_pos _), abs_zero, one_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; constructor <;> linarith
  have hsb : ∀ y : ℝ, |y| < 1 → (sg e.2 / 2, y) ∈ box := by
    intro y hy
    rw [mem_box]; refine ⟨?_, hy⟩
    simp only [abs_div, hs]; norm_num [abs_of_pos]
  have hl := hloc e t ht.le
  refine ⟨b1, hsb _ hl.1, ?_, hl.2⟩
  show ν e (0, t) = _
  have e1 : lin (Y.a e.1.1) (Y.b e.1.1) t (sg e.2 / 2, 0) = (sg e.2 * Real.exp (-t) / 2, 0) := by
    refine Prod.ext ?_ ?_
    · simp only [lin, e.1.2.1, neg_mul, one_mul]; ring
    · simp [lin]
  rw [hx, Y.χflow _ _ t (hsb 0 (by simp)) (by rw [e1]; exact b1), e1]
end H4

namespace HB1
open MF

theorem alg (w : E3) (hw : w ≠ 0) (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hs : ∀ v t, Q v t = Q t v)
    (hnd : ∀ v, inner ℝ w v = 0 → (∀ t, inner ℝ w t = 0 → Q v t = 0) → v = 0) :
    ∃ b1 b2 : E3, inner ℝ w b1 = 0 ∧ inner ℝ w b2 = 0 ∧ ∃ a b : ℝ,
      ((a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1)) ∧
      Q b1 b1 = a ∧ Q b2 b2 = b ∧ Q b1 b2 = 0 := by
  classical
  have scale : ∀ x : E3, Q x x ≠ 0 → ∃ σ : ℝ, Q (σ • x) (σ • x) = 1 ∨ Q (σ • x) (σ • x) = -1 := by
    intro x hx
    refine ⟨(√|Q x x|)⁻¹, ?_⟩
    have h0 : 0 < |Q x x| := abs_pos.2 hx
    have h1 : (√|Q x x|)⁻¹ * (√|Q x x|)⁻¹ = |Q x x|⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h0.le]
    have h2 : Q ((√|Q x x|)⁻¹ • x) ((√|Q x x|)⁻¹ • x) = |Q x x|⁻¹ * Q x x := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      rw [← mul_assoc, h1]
    rw [h2]
    rcases lt_or_gt_of_ne hx with h | h
    · right
      rw [abs_of_neg h]
      field_simp
    · left
      rw [abs_of_pos h]
      field_simp
  let T : Submodule ℝ E3 := (ℝ ∙ w)ᗮ
  have hT : ∀ v : E3, v ∈ T ↔ inner ℝ w v = 0 := fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right
  have hd : Module.finrank ℝ T = 2 := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hw
  let B : LinearMap.BilinForm ℝ T := LinearMap.mk₂ ℝ (fun x y : T => Q (x : E3) (y : E3))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have hB : LinearMap.IsSymm B := ⟨fun x y => hs x y⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let v := v0.reindex (finCongr hd)
  have ho : ∀ i j : Fin 2, i ≠ j → Q (v i : E3) (v j : E3) = 0 := by
    intro i j hij
    have hij' : (finCongr hd).symm i ≠ (finCongr hd).symm j := fun h => hij ((finCongr hd).symm.injective h)
    have h := hv0 hij'
    have h' : B (v0 ((finCongr hd).symm i)) (v0 ((finCongr hd).symm j)) = 0 := h
    simpa [v, B] using h'
  have hne : ∀ i, Q (v i : E3) (v i : E3) ≠ 0 := by
    intro i h
    apply v.ne_zero i
    apply Subtype.ext
    refine hnd _ ((hT _).1 (v i).2) ?_
    intro t ht
    have h1 := v.sum_repr ⟨t, (hT t).2 ht⟩
    rw [Fin.sum_univ_two] at h1
    have h2 : t = (v.repr ⟨t, (hT t).2 ht⟩ 0) • (v 0 : E3) + (v.repr ⟨t, (hT t).2 ht⟩ 1) • (v 1 : E3) := by
      have := congrArg (fun x : T => (x : E3)) h1
      simpa using this.symm
    rw [h2, map_add, map_smul, map_smul]
    fin_cases i
    · have h3 := ho 0 1 (by decide)
      simp only [Fin.zero_eta] at h ⊢
      rw [h, h3]; simp
    · have h3 := ho 1 0 (by decide)
      simp only [Fin.mk_one] at h ⊢
      rw [h, h3]; simp
  obtain ⟨σ, hσ⟩ := scale _ (hne 0)
  obtain ⟨τ, hτ⟩ := scale _ (hne 1)
  have m0 : inner ℝ w (σ • (v 0 : E3)) = 0 := by
    rw [inner_smul_right, (hT _).1 (v 0).2, mul_zero]
  have m1 : inner ℝ w (τ • (v 1 : E3)) = 0 := by
    rw [inner_smul_right, (hT _).1 (v 1).2, mul_zero]
  have o1 : Q (σ • (v 0 : E3)) (τ • (v 1 : E3)) = 0 := by
    simp [ho 0 1 (by decide)]
  have o2 : Q (τ • (v 1 : E3)) (σ • (v 0 : E3)) = 0 := by
    simp [ho 1 0 (by decide)]
  rcases hσ with h0 | h0 <;> rcases hτ with h1 | h1
  · exact ⟨_, _, m0, m1, 1, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), h0, h1, o1⟩
  · exact ⟨_, _, m1, m0, -1, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), h1, h0, o2⟩
  · exact ⟨_, _, m0, m1, -1, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), h0, h1, o1⟩
  · exact ⟨_, _, m0, m1, -1, -1, Or.inl ⟨rfl, rfl⟩, h0, h1, o1⟩

theorem frame (w b1 b2 : E3) (hw : w ≠ 0) (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (h1 : inner ℝ w b1 = 0) (h2 : inner ℝ w b2 = 0) (q1 : Q b1 b1 ≠ 0) (q2 : Q b2 b2 ≠ 0)
    (q12 : Q b1 b2 = 0) (q21 : Q b2 b1 = 0) :
    ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3, ∀ y, e y = y.1 • b1 + y.2.1 • b2 + y.2.2 • w := by
  let l : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := (LinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight b1 +
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b2 +
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight w
  have hl : ∀ y, l y = y.1 • b1 + y.2.1 • b2 + y.2.2 • w := fun y => by simp [l]
  have inj : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 ?_
    intro y hy
    rw [hl] at hy
    have z0 : y.2.2 = 0 := by
      have := congrArg (fun x => inner ℝ w x) hy
      simp only [inner_add_right, inner_smul_right, h1, h2, mul_zero, zero_add, inner_zero_right] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (inner_self_eq_zero.1 h) hw
    rw [z0, zero_smul, add_zero] at hy
    have x0 : y.1 = 0 := by
      have := congrArg (fun x => Q x b1) hy
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, q21, mul_zero, add_zero, map_zero, _root_.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_right q1
    have x1 : y.2.1 = 0 := by
      have := congrArg (fun x => Q x b2) hy
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, q12, mul_zero, zero_add, map_zero, _root_.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_right q2
    exact Prod.ext x0 (Prod.ext x1 z0)
  refine ⟨(LinearMap.linearEquivOfInjective l inj (by simp)).toContinuousLinearEquiv, fun y => ?_⟩
  rw [← hl y]
  rfl

theorem nb (b1 b2 : E3) (y1 y2 s t : ℝ) (hs : |s| = |y1|) (ht : |t| = |y2|) :
    ‖s • b1 + t • b2‖ ≤ (‖b1‖ + ‖b2‖) * (|y1| + |y2|) := by
  have h1 : ‖s • b1 + t • b2‖ ≤ ‖s • b1‖ + ‖t • b2‖ := norm_add_le _ _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs, ht] at h1
  nlinarith [mul_nonneg (abs_nonneg y1) (norm_nonneg b2), mul_nonneg (abs_nonneg y2) (norm_nonneg b1)]

set_option maxHeartbeats 2000000 in
theorem est (g : E3 → ℝ) (p w b1 b2 : E3) (hw : w ≠ 0) (r : ℝ) (hr0 : r ≠ 0)
    (H : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (hg1 : HasFDerivAt g (fderiv ℝ g p) p) (hg2 : HasFDerivAt (fderiv ℝ g) H p)
    (hr : ∀ v, fderiv ℝ g p v = r * inner ℝ w v) (h1 : inner ℝ w b1 = 0) (h2 : inner ℝ w b2 = 0)
    (a b : ℝ) (ha : a * a = 1) (hb : b * b = 1) (q1 : H b1 b1 = r * a) (q2 : H b2 b2 = r * b)
    (q12 : H b1 b2 = 0) (q21 : H b2 b1 = 0) :
    ∀ᶠ x in 𝓝 p, ∀ y1 y2 z : ℝ, x - p = y1 • b1 + y2 • b2 + z • w → g x = g p →
      (y1, y2) ≠ (0, 0) → 0 < r * fderiv ℝ g x ((a * y1) • b1 + (b * y2) • b2) := by
  obtain ⟨M, hM⟩ : ∃ M, M = ‖b1‖ + ‖b2‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hrp : 0 < |r| := abs_pos.2 hr0
  obtain ⟨k, hk⟩ : ∃ k, k = |r| * ‖w‖ ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = |r| * (‖H w‖ * (2 * M / k) * M + 2 * M * M) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε > 0, ε * ‖w‖ ≤ k / 2 ∧ ε * C < r ^ 2 / 2 := by
    refine ⟨min (k / (2 * ‖w‖)) (r ^ 2 / (4 * (C + 1))), by positivity, ?_, ?_⟩
    · calc _ ≤ k / (2 * ‖w‖) * ‖w‖ := by gcongr; exact min_le_left _ _
        _ = k / 2 := by field_simp
    · calc _ ≤ r ^ 2 / (4 * (C + 1)) * C := by gcongr; exact min_le_right _ _
        _ < r ^ 2 / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have o1 := hg1.isLittleO.def hε
  have o2 := hg2.isLittleO.def hε
  filter_upwards [o1, o2] with x h1' h2' y1 y2 z hd hgx hne
  have aa : |a| = 1 := by
    rcases mul_self_eq_one_iff.1 ha with h | h <;> simp [h]
  have bb : |b| = 1 := by
    rcases mul_self_eq_one_iff.1 hb with h | h <;> simp [h]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = |y1| + |y2| := ⟨_, rfl⟩
  have hsq : ρ ^ 2 ≤ 2 * (y1 ^ 2 + y2 ^ 2) := by
    rw [hρ, ← sq_abs y1, ← sq_abs y2]
    nlinarith [sq_nonneg (|y1| - |y2|)]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hypos : 0 < y1 ^ 2 + y2 ^ 2 := by
    by_contra hcon
    have e1 : y1 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    have e2 : y2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    exact hne (by rw [e1, e2])
  have hρp : 0 < ρ := by
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : |y1| = 0 := by linarith [abs_nonneg y1, abs_nonneg y2]
      have e2 : |y2| = 0 := by linarith [abs_nonneg y1, abs_nonneg y2]
      exact hne (by rw [abs_eq_zero.1 e1, abs_eq_zero.1 e2])
  have nb : ∀ s t : ℝ, |s| = |y1| → |t| = |y2| → ‖s • b1 + t • b2‖ ≤ M * ρ := by
    intro s t hs ht
    rw [hM, hρ]
    exact nb b1 b2 y1 y2 s t hs ht
  have i1 : fderiv ℝ g p (x - p) = r * (z * ‖w‖ ^ 2) := by
    rw [hr, hd]
    simp only [inner_add_right, inner_smul_right, h1, h2, real_inner_self_eq_norm_sq]
    ring
  have z1 : |z| * k ≤ ε * ‖x - p‖ := by
    rw [hgx, i1, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖w‖)] at h1'
    calc _ = |r| * (|z| * ‖w‖ ^ 2) := by rw [hk]; ring
      _ ≤ _ := h1'
  have d1 : ‖x - p‖ ≤ M * ρ + |z| * ‖w‖ := by
    rw [hd]
    calc _ ≤ ‖y1 • b1 + y2 • b2‖ + ‖z • w‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact nb _ _ rfl rfl
  have z2 : |z| * ‖w‖ ≤ ‖x - p‖ / 2 := by
    have : (|z| * ‖w‖) * k ≤ (‖x - p‖ / 2) * k := by
      calc _ = (|z| * k) * ‖w‖ := by ring
        _ ≤ (ε * ‖x - p‖) * ‖w‖ := by gcongr
        _ = (ε * ‖w‖) * ‖x - p‖ := by ring
        _ ≤ (k / 2) * ‖x - p‖ := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hk0
  have d2 : ‖x - p‖ ≤ 2 * M * ρ := by linarith
  have z3 : |z| ≤ ε * (2 * M / k) * ρ := by
    have : |z| * k ≤ (ε * (2 * M / k) * ρ) * k := by
      calc _ ≤ ε * ‖x - p‖ := z1
        _ ≤ ε * (2 * M * ρ) := by gcongr
        _ = _ := by field_simp
    exact le_of_mul_le_mul_right this hk0
  obtain ⟨v', hv'⟩ : ∃ v', v' = (a * y1) • b1 + (b * y2) • b2 := ⟨_, rfl⟩
  have v1 : ‖v'‖ ≤ M * ρ := by
    rw [hv']
    exact nb _ _ (by rw [abs_mul, aa, one_mul]) (by rw [abs_mul, bb, one_mul])
  obtain ⟨R, hR⟩ : ∃ R, R = fderiv ℝ g x - fderiv ℝ g p - H (x - p) := ⟨_, rfl⟩
  rw [← hR] at h2'
  have pv : fderiv ℝ g p v' = 0 := by
    rw [hr, hv']
    simp only [inner_add_right, inner_smul_right, h1, h2]
    ring
  have Hv : H (x - p) v' = r * (y1 ^ 2 + y2 ^ 2) + z * H w v' := by
    have e1 : H (x - p) v' = y1 * H b1 v' + y2 * H b2 v' + z * H w v' := by
      rw [hd]; simp
    have e2 : H b1 v' = y1 * r := by
      rw [hv']; simp only [map_add, map_smul, smul_eq_mul, q1, q12]
      linear_combination (y1 * r) * ha
    have e3 : H b2 v' = y2 * r := by
      rw [hv']; simp only [map_add, map_smul, smul_eq_mul, q2, q21]
      linear_combination (y2 * r) * hb
    rw [e1, e2, e3]; ring
  have main : fderiv ℝ g x v' = r * (y1 ^ 2 + y2 ^ 2) + (z * H w v' + R v') := by
    have : fderiv ℝ g x v' = R v' + fderiv ℝ g p v' + H (x - p) v' := by
      rw [hR]; simp; ring
    rw [this, pv, Hv]; ring
  rw [← hv', main]
  have b1' : |z * H w v'| ≤ ε * (2 * M / k) * ρ * (‖H w‖ * (M * ρ)) := by
    rw [abs_mul]
    gcongr
    calc |H w v'| ≤ ‖H w‖ * ‖v'‖ := (H w).le_opNorm v'
      _ ≤ _ := by gcongr
  have b2' : |R v'| ≤ ε * (2 * M * ρ) * (M * ρ) := by
    calc |R v'| ≤ ‖R‖ * ‖v'‖ := R.le_opNorm v'
      _ ≤ (ε * ‖x - p‖) * (M * ρ) := by gcongr
      _ ≤ _ := by gcongr
  have b3 : |r * (z * H w v' + R v')| ≤ ε * C * ρ ^ 2 := by
    rw [abs_mul]
    calc _ ≤ |r| * (ε * (2 * M / k) * ρ * (‖H w‖ * (M * ρ)) + ε * (2 * M * ρ) * (M * ρ)) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add b1' b2')
      _ = _ := by rw [hC]; ring
  have b4 : ε * C * ρ ^ 2 < r ^ 2 / 2 * ρ ^ 2 := by gcongr
  have b5 := neg_abs_le (r * (z * H w v' + R v'))
  nlinarith

end HB1

namespace HB1
open MF

theorem chart (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (p : E3) (hp : p ∈ Ω)
    (w : E3) (hw : w ≠ 0) (r : ℝ) (hr0 : r ≠ 0) (hr : ∀ v, fderiv ℝ g p v = r * inner ℝ w v)
    (hnd : ∀ v, inner ℝ w v = 0 → (∀ t, inner ℝ w t = 0 → fderiv ℝ (fderiv ℝ g) p v t = 0) → v = 0) :
    ∃ a b : ℝ, ((a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1)) ∧
      ∃ F : OpenPartialHomeomorph E3 (ℝ × ℝ × ℝ), (p ∈ F.source ∧ F.source ⊆ Ω) ∧
        F p = (0, 0, g p) ∧ (∀ x ∈ F.source, (F x).2.2 = g x) ∧ ContDiffOn ℝ 2 F F.source ∧
        ContDiffOn ℝ 2 F.symm F.target ∧
        ∀ y ∈ F.target, y.2.2 = g p → (y.1, y.2.1) ≠ (0, 0) →
          inner ℝ w (fderiv ℝ F.symm y (a * y.1, b * y.2.1, 0)) < 0 := by
  have hgat : ∀ x ∈ Ω, ContDiffAt ℝ 4 g x := fun x hx => hg.contDiffAt (hΩ.mem_nhds hx)
  have hgd : ∀ x ∈ Ω, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hgat x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hg1 : ∀ x ∈ Ω, ContDiffAt ℝ 3 (fderiv ℝ g) x := fun x hx =>
    (hgat x hx).fderiv_right (by norm_num)
  obtain ⟨H, hHdef⟩ : ∃ H, H = fderiv ℝ (fderiv ℝ g) p := ⟨_, rfl⟩
  have hH : HasFDerivAt (fderiv ℝ g) H p := by
    rw [hHdef]; exact ((hg1 p hp).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ v t, H v t = H t v := by
    intro v t
    rw [hHdef]
    exact (hgat p hp).isSymmSndFDerivAt (by simp; norm_num) v t
  rw [← hHdef] at hnd
  obtain ⟨b1, b2, h1, h2, a, b, hs, q1, q2, q12⟩ := alg w hw (r⁻¹ • H)
    (fun v t => by simp [hsym v t])
    (fun v hv h => hnd v hv fun t ht => by simpa [hr0] using h t ht)
  have ha : a * a = 1 := by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hb : b * b = 1 := by rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have hsm : ∀ v t, H v t = r * (r⁻¹ • H) v t := by
    intro v t
    simp only [_root_.smul_apply, smul_eq_mul]
    field_simp
  have Q1 : H b1 b1 = r * a := by rw [hsm, q1]
  have Q2 : H b2 b2 = r * b := by rw [hsm, q2]
  have Q12 : H b1 b2 = 0 := by rw [hsm, q12, mul_zero]
  have Q21 : H b2 b1 = 0 := by rw [hsym, Q12]
  obtain ⟨e, he⟩ := frame w b1 b2 hw H h1 h2 (by rw [Q1]; exact mul_ne_zero hr0 ha0)
    (by rw [Q2]; exact mul_ne_zero hr0 hb0) Q12 Q21
  have hdec : ∀ v, v = (e.symm v).1 • b1 + (e.symm v).2.1 • b2 + (e.symm v).2.2 • w := by
    intro v
    rw [← he, e.apply_symm_apply]
  let F0 : E3 → ℝ × ℝ × ℝ := fun x => ((e.symm (x - p)).1, (e.symm (x - p)).2.1, g x)
  let D : E3 → E3 →L[ℝ] ℝ × ℝ × ℝ := fun x =>
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (e.symm : E3 →L[ℝ] ℝ × ℝ × ℝ)).prod
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (e.symm : E3 →L[ℝ] ℝ × ℝ × ℝ)).prod (fderiv ℝ g x))
  have hDapp : ∀ x v, D x v = ((e.symm v).1, (e.symm v).2.1, fderiv ℝ g x v) := fun x v => rfl
  have hl : ∀ x, HasFDerivAt (fun x => e.symm (x - p)) (e.symm : E3 →L[ℝ] ℝ × ℝ × ℝ) x := by
    intro x
    have := (e.symm : E3 →L[ℝ] ℝ × ℝ × ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have hF' : ∀ x ∈ Ω, HasFDerivAt F0 (D x) x := by
    intro x hx
    have k1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x (hl x)
    have k2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp x (hl x)
    exact k1.prodMk (k2.prodMk (hgd x hx))
  have hlc : ContDiff ℝ 2 (fun x => e.symm (x - p)) :=
    e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hF : ∀ x ∈ Ω, ContDiffAt ℝ 2 F0 x := by
    intro x hx
    exact hlc.fst.contDiffAt.prodMk (hlc.snd.fst.contDiffAt.prodMk ((hgat x hx).of_le (by norm_num)))
  have hDe : ∀ x, fderiv ℝ g x w ≠ 0 → ∃ f' : E3 ≃L[ℝ] ℝ × ℝ × ℝ, (f' : E3 →L[ℝ] ℝ × ℝ × ℝ) = D x := by
    intro x hx
    have inj : Function.Injective (D x : E3 →ₗ[ℝ] ℝ × ℝ × ℝ) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      intro v hv
      have hv' : ((e.symm v).1, (e.symm v).2.1, fderiv ℝ g x v) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := hv
      have e1 : (e.symm v).1 = 0 := congrArg Prod.fst hv'
      have e2 : (e.symm v).2.1 = 0 := congrArg (fun y => y.2.1) hv'
      have e3 : fderiv ℝ g x v = 0 := congrArg (fun y => y.2.2) hv'
      have h := hdec v
      rw [e1, e2, zero_smul, zero_smul, zero_add, zero_add] at h
      rw [h, map_smul, smul_eq_mul] at e3
      rw [h, (mul_eq_zero.1 e3).resolve_right hx, zero_smul]
    refine ⟨(LinearMap.linearEquivOfInjective _ inj (by simp)).toContinuousLinearEquiv, ?_⟩
    ext1 v
    rfl
  have hwpos : 0 < r * fderiv ℝ g p w := by
    rw [hr, real_inner_self_eq_norm_sq, ← mul_assoc]
    have := norm_pos_iff.2 hw
    have := mul_self_pos.2 hr0
    positivity
  have ev1 : ∀ᶠ x in 𝓝 p, 0 < r * fderiv ℝ g x w := by
    have hc : ContinuousAt (fun x => r * fderiv ℝ g x w) p :=
      continuousAt_const.mul ((hg1 p hp).continuousAt.clm_apply continuousAt_const)
    exact hc.eventually (lt_mem_nhds hwpos)
  have ev := (hΩ.eventually_mem hp).and (ev1.and (est g p w b1 b2 hw r hr0 H (hgd p hp) hH hr h1 h2 a b
    ha hb Q1 Q2 Q12 Q21))
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 ev
  obtain ⟨F, hFc, hpF, hFN⟩ : ∃ F : OpenPartialHomeomorph E3 (ℝ × ℝ × ℝ), (F : E3 → ℝ × ℝ × ℝ) = F0 ∧
      p ∈ F.source ∧ F.source ⊆ N := by
    obtain ⟨f', hf'⟩ := hDe p (right_ne_zero_of_mul hwpos.ne')
    have hfd : HasFDerivAt F0 (f' : E3 →L[ℝ] ℝ × ℝ × ℝ) p := by rw [hf']; exact hF' p hp
    have hst : HasStrictFDerivAt F0 (f' : E3 →L[ℝ] ℝ × ℝ × ℝ) p :=
      (hF p hp).hasStrictFDerivAt' hfd (by norm_num)
    exact ⟨(hst.toOpenPartialHomeomorph F0).restrOpen N hNo, rfl,
      ⟨hst.mem_toOpenPartialHomeomorph_source, hpN⟩, inter_subset_right⟩
  have hFd : ∀ y ∈ F.target, ContDiffAt ℝ 2 F.symm y := by
    intro y hy
    have hx := hN _ (hFN (F.map_target hy))
    obtain ⟨f', hf'⟩ := hDe (F.symm y) (right_ne_zero_of_mul hx.2.1.ne')
    refine F.contDiffAt_symm (f₀' := f') hy ?_ ?_
    · rw [hf', hFc]; exact hF' _ hx.1
    · rw [hFc]; exact hF _ hx.1
  refine ⟨a, b, hs, F, ⟨hpF, fun x hx => (hN x (hFN hx)).1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFc]; simp [F0]
  · intro x _
    rw [hFc]
  · rw [hFc]
    exact fun x hx => (hF x (hN x (hFN hx)).1).contDiffWithinAt
  · exact fun y hy => (hFd y hy).contDiffWithinAt
  · intro y hy hyc hne
    obtain ⟨hxΩ, hpos, hest⟩ := hN _ (hFN (F.map_target hy))
    have hxy : F0 (F.symm y) = y := by rw [← hFc]; exact F.right_inv hy
    have hG : HasFDerivAt F.symm (fderiv ℝ F.symm y) y :=
      ((hFd y hy).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (hF' _ hxΩ).comp y hG
    have hid : HasFDerivAt (F0 ∘ F.symm) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) y := by
      refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [F.open_target.mem_nhds hy] with t ht
      show F0 (F.symm t) = t
      rw [← hFc]; exact F.right_inv ht
    have hk : ∀ t, D (F.symm y) (fderiv ℝ F.symm y t) = t := fun t =>
      congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L t) (hcomp.unique hid)
    have h := hk (a * y.1, b * y.2.1, 0)
    obtain ⟨v, hv⟩ : ∃ v, v = fderiv ℝ F.symm y (a * y.1, b * y.2.1, 0) := ⟨_, rfl⟩
    rw [← hv, hDapp] at h
    rw [← hv]
    have e1 : (e.symm v).1 = a * y.1 := congrArg Prod.fst h
    have e2 : (e.symm v).2.1 = b * y.2.1 := congrArg (fun y => y.2.1) h
    have e3 : fderiv ℝ g (F.symm y) v = 0 := congrArg (fun y => y.2.2) h
    have x1 : (e.symm (F.symm y - p)).1 = y.1 := by
      have k := congrArg Prod.fst hxy
      exact k
    have x2 : (e.symm (F.symm y - p)).2.1 = y.2.1 := by
      have k := congrArg (fun y => y.2.1) hxy
      exact k
    have x3 : g (F.symm y) = y.2.2 := by
      have k := congrArg (fun y => y.2.2) hxy
      exact k
    have hd := hdec (F.symm y - p)
    rw [x1, x2] at hd
    have hA := hest _ _ _ hd (x3.trans hyc) hne
    have hdv := hdec v
    rw [e1, e2] at hdv
    obtain ⟨z, hz⟩ : ∃ z, z = (e.symm v).2.2 := ⟨_, rfl⟩
    rw [← hz] at hdv
    rw [hdv, map_add, map_smul, smul_eq_mul] at e3
    have hin : inner ℝ w v = z * ‖w‖ ^ 2 := by
      rw [hdv]
      simp only [inner_add_right, inner_smul_right, h1, h2, real_inner_self_eq_norm_sq]
      ring
    rw [hin]
    have hzneg : z < 0 := by
      by_contra hcon
      have := mul_nonneg (not_lt.1 hcon) hpos.le
      have e4 : r * fderiv ℝ g (F.symm y) ((a * y.1) • b1 + (b * y.2.1) • b2) +
          z * (r * fderiv ℝ g (F.symm y) w) = 0 := by
        linear_combination r * e3
      linarith
    have := norm_pos_iff.2 hw
    exact mul_neg_of_neg_of_pos hzneg (by positivity)

noncomputable def J : (E3 →L[ℝ] ℝ) →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun f => (InnerProductSpace.toDual ℝ E3).symm f
    map_add' := fun f h => map_add _ f h
    map_smul' := fun c f => by simp }

theorem J_inner (f : E3 →L[ℝ] ℝ) (v : E3) : inner ℝ (J f) v = f v :=
  InnerProductSpace.toDual_symm_apply

theorem J_norm (f : E3 →L[ℝ] ℝ) : ‖J f‖ = ‖f‖ :=
  LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E3).symm f

noncomputable def Psi (g : E3 → ℝ) (x : E3) : E3 :=
  (Real.exp (g x) * ‖J (fderiv ℝ g x)‖⁻¹) • J (fderiv ℝ g x)

theorem J_ne (f : E3 →L[ℝ] ℝ) (hf : f ≠ 0) : J f ≠ 0 := by
  rw [← norm_pos_iff, J_norm]; exact norm_pos_iff.2 hf

theorem Psi_norm (g : E3 → ℝ) (x : E3) (h : fderiv ℝ g x ≠ 0) : ‖Psi g x‖ = Real.exp (g x) := by
  have := norm_pos_iff.2 (J_ne _ h)
  rw [Psi, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  field_simp

theorem coef_smooth (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (x : E3)
    (hx : x ∈ Ω) (h : fderiv ℝ g x ≠ 0) :
    ContDiffAt ℝ 2 (fun x => Real.exp (g x) * ‖J (fderiv ℝ g x)‖⁻¹) x ∧
      ContDiffAt ℝ 2 (fun x => J (fderiv ℝ g x)) x := by
  have h0 : ContDiffAt ℝ 4 g x := hg.contDiffAt (hΩ.mem_nhds hx)
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ g) x := h0.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 2 (fun x => J (fderiv ℝ g x)) x := J.contDiff.contDiffAt.comp x h1
  exact ⟨(h0.of_le (by norm_num)).exp.mul ((h2.norm ℝ (J_ne _ h)).inv (norm_ne_zero_iff.2 (J_ne _ h))), h2⟩

theorem Psi_smooth (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (x : E3)
    (hx : x ∈ Ω) (h : fderiv ℝ g x ≠ 0) : ContDiffAt ℝ 2 (Psi g) x :=
  (coef_smooth Ω hΩ g hg x hx h).1.smul (coef_smooth Ω hΩ g hg x hx h).2

theorem Psi_crit (g : E3 → ℝ) (x w : E3) (hw : w ≠ 0) (r : ℝ) (h : fderiv ℝ g x ≠ 0)
    (hr : ∀ v, fderiv ℝ g x v = r * inner ℝ w v) (hc : g x = Real.log ‖w‖) :
    Psi g x = w ∨ Psi g x = -w := by
  have hwp := norm_pos_iff.2 hw
  have hJ : J (fderiv ℝ g x) = r • w := by
    refine ext_inner_right ℝ fun v => ?_
    rw [J_inner, hr, real_inner_smul_left]
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply h
    ext v
    rw [hr]; simp
  rw [Psi, hJ, hc, Real.exp_log hwp, norm_smul, Real.norm_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hr0 with h | h
  · right
    rw [abs_of_neg h, ← neg_one_smul ℝ w]
    congr 1
    field_simp
  · left
    rw [abs_of_pos h]
    conv_rhs => rw [← one_smul ℝ w]
    congr 1
    field_simp

theorem Psi_conv (g : E3 → ℝ) (x w : E3) (h : fderiv ℝ g x ≠ 0) (hw : Psi g x = w ∨ Psi g x = -w) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ v, fderiv ℝ g x v = r * inner ℝ w v := by
  have hn := norm_pos_iff.2 (J_ne _ h)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.exp (g x) * ‖J (fderiv ℝ g x)‖⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; positivity
  have h1 : ∀ v, inner ℝ (Psi g x) v = φ * fderiv ℝ g x v := by
    intro v
    rw [Psi, ← hφ, real_inner_smul_left, J_inner]
  rcases hw with hw | hw
  · refine ⟨φ⁻¹, inv_ne_zero hφ0, fun v => ?_⟩
    rw [← hw, h1]; field_simp
  · refine ⟨-φ⁻¹, neg_ne_zero.2 (inv_ne_zero hφ0), fun v => ?_⟩
    have : w = - Psi g x := by rw [hw, neg_neg]
    rw [this, inner_neg_left, h1]; field_simp

theorem nondeg (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (p : E3) (hp : p ∈ Ω)
    (w : E3) (h : fderiv ℝ g p ≠ 0) (r : ℝ) (hr0 : r ≠ 0) (hr : ∀ v, fderiv ℝ g p v = r * inner ℝ w v)
    (hinj : ∀ v, fderiv ℝ (Psi g) p v = 0 → v = 0) (v : E3) (hv : inner ℝ w v = 0)
    (hH : ∀ t, inner ℝ w t = 0 → fderiv ℝ (fderiv ℝ g) p v t = 0) : v = 0 := by
  apply hinj
  have hn := norm_pos_iff.2 (J_ne _ h)
  have h0 : ContDiffAt ℝ 4 g p := hg.contDiffAt (hΩ.mem_nhds hp)
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
    ((h0.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun x => J (fderiv ℝ g x)) (J.comp (fderiv ℝ (fderiv ℝ g) p)) p :=
    J.hasFDerivAt.comp p h1
  have h3 := ((coef_smooth Ω hΩ g hg p hp h).1.differentiableAt (by norm_num)).hasFDerivAt
  have h4 : HasFDerivAt (Psi g) _ p := h3.smul h2
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.exp (g p) * ‖J (fderiv ℝ g p)‖⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := by rw [hφ]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, fderiv ℝ (Psi g) p v =
      φ • J (fderiv ℝ (fderiv ℝ g) p v) + μ • J (fderiv ℝ g p) := by
    rw [h4.fderiv, hφ]
    exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = fderiv ℝ (Psi g) p v := ⟨_, rfl⟩
  have hperp : ∀ t, inner ℝ w t = 0 → inner ℝ d t = 0 := by
    intro t ht
    rw [hd, hμ, inner_add_left, real_inner_smul_left, real_inner_smul_left, J_inner, J_inner, hH t ht, hr, ht]
    ring
  have hg' : HasFDerivAt g (fderiv ℝ g p) p := (h0.differentiableAt (by norm_num)).hasFDerivAt
  have hP : HasFDerivAt (Psi g) (fderiv ℝ (Psi g) p) p :=
    ((Psi_smooth Ω hΩ g hg p hp h).differentiableAt (by norm_num)).hasFDerivAt
  have k1 : HasFDerivAt (fun x => ‖Psi g x‖ ^ 2) _ p := hP.norm_sq
  have k2 : HasFDerivAt (fun x => Real.exp (g x) ^ 2) _ p := hg'.exp.pow 2
  have hev : (fun x => ‖Psi g x‖ ^ 2) =ᶠ[𝓝 p] fun x => Real.exp (g x) ^ 2 := by
    have : ∀ᶠ x in 𝓝 p, fderiv ℝ g x ≠ 0 := h1.continuousAt.eventually_ne h
    filter_upwards [this] with x hx
    rw [Psi_norm g x hx]
  have k3 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) (k1.unique (k2.congr_of_eventuallyEq hev))
  have hgv : fderiv ℝ g p v = 0 := by rw [hr, hv, mul_zero]
  have k4 : inner ℝ (Psi g p) d = 0 := by
    simp [hgv] at k3
    rw [hd]; exact k3
  have k5 : inner ℝ w d = 0 := by
    have : inner ℝ (Psi g p) d = φ * (r * inner ℝ w d) := by
      rw [Psi, ← hφ, real_inner_smul_left, J_inner, hr]
    rw [this] at k4
    exact (mul_eq_zero.1 ((mul_eq_zero.1 k4).resolve_left hφ0)).resolve_left hr0
  rw [← hd]
  exact inner_self_eq_zero.1 (hperp d k5)

theorem B1 (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 : ℝ)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) :
    ∃ c > c0, ∃ u : E3, u ≠ 0 ∧ Nonempty (Loc Ω g c u) := by
  let s : Set E3 := {x | x ∈ Ω ∧ c0 < g x ∧ (fderiv ℝ (Psi g) x).det = 0}
  have hs : MeasureTheory.volume (Psi g '' s) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fderiv ℝ (Psi g)) (fun x hx => ?_) (fun x hx => hx.2.2)
    exact (((Psi_smooth Ω hΩ g hg x hx.1 (hc x hx.1 hx.2.1.le)).differentiableAt
      (by norm_num)).hasFDerivAt).hasFDerivWithinAt
  have hs' : MeasureTheory.volume (-(Psi g '' s)) = 0 := by
    rw [MeasureTheory.Measure.measure_neg, hs]
  obtain ⟨w, hwn, hw1, hw2⟩ : ∃ w : E3, Real.exp c0 < ‖w‖ ∧ w ∉ Psi g '' s ∧ -w ∉ Psi g '' s := by
    by_contra hcon
    push Not at hcon
    have hsub : {w : E3 | Real.exp c0 < ‖w‖} ⊆ Psi g '' s ∪ -(Psi g '' s) := by
      intro w hw
      by_cases h : w ∈ Psi g '' s
      · exact Or.inl h
      · exact Or.inr (hcon w hw h)
    have h0 : MeasureTheory.volume {w : E3 | Real.exp c0 < ‖w‖} = 0 :=
      MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hs hs')
    have hop : IsOpen {w : E3 | Real.exp c0 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hne : {w : E3 | Real.exp c0 < ‖w‖}.Nonempty := by
      refine ⟨EuclideanSpace.single 0 (Real.exp c0 + 1), ?_⟩
      show Real.exp c0 < ‖(EuclideanSpace.single 0 (Real.exp c0 + 1) : E3)‖
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    exact (hop.measure_pos MeasureTheory.volume hne).ne' h0
  have hwp : 0 < ‖w‖ := (Real.exp_pos _).trans hwn
  have hw : w ≠ 0 := norm_pos_iff.1 hwp
  have hcc : c0 < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt hwp).2 hwn
  have hdg : ∀ x ∈ Ω, g x = Real.log ‖w‖ → fderiv ℝ g x ≠ 0 := fun x hx h =>
    hc x hx (by rw [h]; exact hcc.le)
  let P : Set E3 := {x | x ∈ Ω ∧ g x = Real.log ‖w‖ ∧ (Psi g x = w ∨ Psi g x = -w)}
  have hker : ∀ x ∈ P, LinearMap.ker (fderiv ℝ (Psi g) x : E3 →ₗ[ℝ] E3) = ⊥ := by
    rintro x ⟨hx, hgx, hPx⟩
    by_contra hcon
    have hdet : (fderiv ℝ (Psi g) x).det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hcon
    have hxs : x ∈ s := ⟨hx, by rw [hgx]; exact hcc, hdet⟩
    rcases hPx with h | h
    · exact hw1 ⟨x, hxs, h⟩
    · exact hw2 ⟨x, hxs, h⟩
  have hS : IsCompact (Ω ∩ g ⁻¹' {Real.log ‖w‖}) := by
    have hK := hproper (Real.log ‖w‖)
    have hcl : IsClosed ((Ω ∩ g ⁻¹' Iic (Real.log ‖w‖)) ∩ g ⁻¹' {Real.log ‖w‖}) :=
      (hg.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    refine hK.of_isClosed_subset ?_ (fun x hx => ⟨hx.1, le_of_eq hx.2⟩)
    convert hcl using 1
    ext x
    constructor
    · exact fun hx => ⟨⟨hx.1, le_of_eq hx.2⟩, hx.2⟩
    · exact fun hx => ⟨hx.1.1, hx.2⟩
  have hfin : P.Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hS
      (fun x hx => ⟨hx.1, hx.2.1⟩)
    have hfr : ∃ᶠ y in 𝓝[≠] x, y ∈ P := accPt_iff_frequently_nhdsNE.1 hacc
    have hsm := Psi_smooth Ω hΩ g hg x hx.1 (hdg x hx.1 hx.2)
    have hxP : x ∈ P := by
      refine ⟨hx.1, hx.2, ?_⟩
      by_contra hcon
      push Not at hcon
      have e1 := hsm.continuousAt.eventually_ne hcon.1
      have e2 := hsm.continuousAt.eventually_ne hcon.2
      have e3 := (e1.and e2).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
      obtain ⟨y, hy, hy'⟩ := (hfr.and_eventually e3).exists
      rcases hy.2.2 with h | h
      · exact hy'.1 h
      · exact hy'.2 h
    obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith _ (hker x hxP)
    have hd : HasFDerivAt (Psi g) (fderiv ℝ (Psi g) x) x :=
      (hsm.differentiableAt (by norm_num)).hasFDerivAt
    have e1 : ∀ᶠ z in 𝓝[≠] x, Psi g z ≠ w := hd.eventually_ne ⟨K, hK⟩
    have e2 : ∀ᶠ z in 𝓝[≠] x, Psi g z ≠ -w := hd.eventually_ne ⟨K, hK⟩
    obtain ⟨y, hy, hy'⟩ := (hfr.and_eventually (e1.and e2)).exists
    rcases hy.2.2 with h | h
    · exact hy'.1 h
    · exact hy'.2 h
  have hr : ∀ i : P, ∃ r : ℝ, r ≠ 0 ∧ ∀ v, fderiv ℝ g i v = r * inner ℝ w v := fun i =>
    Psi_conv g i w (hdg i i.2.1 i.2.2.1) i.2.2.2
  choose r hr0 hr using hr
  have hinj : ∀ i : P, ∀ v, fderiv ℝ (Psi g) i v = 0 → v = 0 := by
    intro i v hv
    have : v ∈ LinearMap.ker (fderiv ℝ (Psi g) i : E3 →ₗ[ℝ] E3) := hv
    rw [hker i i.2] at this
    exact this
  have key := fun i : P => chart Ω hΩ g hg i i.2.1 w hw (r i) (hr0 i) (hr i)
    (nondeg Ω hΩ g hg i i.2.1 w (hdg i i.2.1 i.2.2.1) (r i) (hr0 i) (hr i) (hinj i))
  choose a b hsgn F hsrc hF0 hFg hsm hsm' hdesc using key
  refine ⟨Real.log ‖w‖, hcc, w, hw, ⟨?_⟩⟩
  exact
    { I := P
      fin := hfin.to_subtype
      p := fun i => i
      pinj := Subtype.val_injective
      pmem := fun i => ⟨i.2.1, i.2.2.1⟩
      crit := fun x hx hgx ⟨r, hr⟩ => ⟨⟨x, hx, hgx, Psi_crit g x w hw r (hdg x hx hgx) hr hgx⟩, rfl⟩
      a := a
      b := b
      sgn := hsgn
      F := F
      src := hsrc
      F0 := fun i => by rw [hF0 i, i.2.2.1]
      Fg := hFg
      smooth := hsm
      smooth_symm := hsm'
      desc := fun i y hy hyc hne => hdesc i y hy (by rw [hyc, i.2.2.1]) hne }

end HB1

namespace HA2
open MF

theorem outside (R : ℝ) (hR : 0 < R) : IsPreconnected {x : E3 | R ≤ ‖x‖} := by
  have hrk : 1 < Module.rank ℝ E3 := by
    have := Module.lt_rank_of_lt_finrank (R := ℝ) (M := E3) (n := 1) (by simp)
    exact_mod_cast this
  have h1 : IsPreconnected (sphere (0 : E3) 1) := (isConnected_sphere hrk 0 zero_le_one).isPreconnected
  have h2 := (h1.prod (isPreconnected_Ici (a := R))).image (fun p : E3 × ℝ => p.2 • p.1)
    (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · intro hx
    have h0 : 0 < ‖x‖ := hR.trans_le hx
    exact ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨by simp [norm_smul, h0.ne'], hx⟩, by simp [smul_smul, h0.ne']⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hs' : ‖s‖ = 1 := by simpa using hs
    show R ≤ ‖t • s‖
    rw [norm_smul, hs', mul_one]
    exact le_trans ht (le_abs_self t)

theorem intconst {X : Type*} [TopologicalSpace X] (A : Set X) (hA : IsPreconnected A) (Q : X → ℝ)
    (hQ : ContinuousOn Q A) (hn : ∀ x ∈ A, ∃ n : ℤ, Q x = n) (x y : X) (hx : x ∈ A) (hy : y ∈ A) :
    Q x = Q y := by
  have key : ∀ x ∈ A, ∀ y ∈ A, ¬ Q x < Q y := by
    intro x hx y hy hlt
    obtain ⟨n, h1⟩ := hn x hx
    obtain ⟨m, h2⟩ := hn y hy
    have h3 : n < m := by rw [h1, h2] at hlt; exact_mod_cast hlt
    have h4 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h3
    obtain ⟨z, hz, hzq⟩ := hA.intermediate_value hx hy hQ
      (show (n : ℝ) + 1 / 2 ∈ Icc (Q x) (Q y) by rw [h1, h2]; constructor <;> linarith)
    obtain ⟨k, h5⟩ := hn z hz
    have h6 : (2 * k : ℝ) = 2 * n + 1 := by rw [← h5, hzq]; ring
    have h7 : 2 * k = 2 * n + 1 := by exact_mod_cast h6
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

theorem core (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ)
    (hgc : ContinuousOn g Ω) (c : ℝ) (hcl : IsClosed (Ω ∩ g ⁻¹' Iic c)) (ρ : E3 → ℝ) (hρ : Continuous ρ)
    (h01 : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) (hA : ∀ x, x ∉ Ω ∩ g ⁻¹' Iic c → ρ x = 0 ∨ ρ x = 1)
    (hR : ∃ R, ∀ x, R ≤ ‖x‖ → ρ x = 0) (hT : ∀ r, ∃ x ∈ Ω, r < g x ∧ ρ x = 1)
    (brouwer : ∀ F : E3 → E3, Continuous F → (∃ R, ∀ x, R ≤ ‖x‖ → F x = x) → Function.Surjective F) :
    False := by
  classical
  obtain ⟨q0, ⟨K⟩⟩ := id_nullhomotopic Ω
  let F : E3 → E3 := fun x => if h : x ∈ Ω then (K (⟨ρ x, h01 x⟩, ⟨x, h⟩) : E3) else
    if ρ x = 0 then x else q0
  have hF0 : ∀ x, ρ x = 0 → F x = x := by
    intro x h
    by_cases hx : x ∈ Ω
    · have e : (⟨ρ x, h01 x⟩ : unitInterval) = 0 := Subtype.ext h
      simp only [F, dif_pos hx, e, K.apply_zero]
      rfl
    · simp only [F, dif_neg hx, if_pos h]
  have hF1 : ∀ x, ρ x = 1 → F x = q0 := by
    intro x h
    by_cases hx : x ∈ Ω
    · have e : (⟨ρ x, h01 x⟩ : unitInterval) = 1 := Subtype.ext h
      simp only [F, dif_pos hx, e, K.apply_one]
      rfl
    · have : ρ x ≠ 0 := by rw [h]; norm_num
      simp only [F, dif_neg hx, if_neg this]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ Ω
    · have h : ContinuousOn F Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h : Continuous (fun x : Ω => (K (⟨ρ x, h01 x⟩, x) : E3)) := by
          refine continuous_subtype_val.comp (K.continuous.comp (Continuous.prodMk ?_ continuous_id))
          exact (hρ.comp continuous_subtype_val).subtype_mk _
        convert h using 1
        ext1 x
        simp only [F, Set.domRestrict_apply, dif_pos x.2]
      exact h.continuousAt (hΩ.mem_nhds hp)
    · have hev : ∀ᶠ x in 𝓝 p, x ∉ Ω ∩ g ⁻¹' Iic c :=
        hcl.isOpen_compl.eventually_mem (fun h => hp h.1)
      have hev2 : ∀ᶠ x in 𝓝 p, |ρ x - ρ p| < 1 := by
        have hc : ContinuousAt (fun x => |ρ x - ρ p|) p := by fun_prop
        exact hc.eventually (gt_mem_nhds (by simp))
      rcases hA p (fun h => hp h.1) with h0 | h0
      · have : id =ᶠ[𝓝 p] F := by
          filter_upwards [hev, hev2] with x hx hx2
          have h : ρ x = 0 := by
            rcases hA x hx with h | h
            · exact h
            · rw [h, h0] at hx2; norm_num at hx2
          exact (hF0 x h).symm
        exact continuousAt_id.congr this
      · have : (fun _ => (q0 : E3)) =ᶠ[𝓝 p] F := by
          filter_upwards [hev, hev2] with x hx hx2
          have h : ρ x = 1 := by
            rcases hA x hx with h | h
            · rw [h, h0] at hx2; norm_num at hx2
            · exact h
          exact (hF1 x h).symm
        exact continuousAt_const.congr this
  obtain ⟨R, hR⟩ := hR
  have surj := brouwer F hFc ⟨R, fun x hx => hF0 x (hR x hx)⟩
  obtain ⟨p, hp, hp1⟩ : ∃ p, p ∉ Ω ∧ ρ p = 1 := by
    by_contra hcon
    have hcon' : ∀ p, ρ p = 1 → p ∈ Ω := fun p h => by
      by_contra h'
      exact hcon ⟨p, h', h⟩
    have hZ : IsCompact {x | ρ x = 1} := by
      refine (isCompact_closedBall (0 : E3) R).of_isClosed_subset (isClosed_eq hρ continuous_const) ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      by_contra h
      have h1 := hR x (not_le.1 h).le
      have h2 : ρ x = 1 := hx
      rw [h1] at h2
      norm_num at h2
    obtain ⟨M, hM⟩ := (hZ.image_of_continuousOn (hgc.mono hcon')).bddAbove
    obtain ⟨x, _, hx1, hx2⟩ := hT M
    exact absurd (hM ⟨x, hx2, rfl⟩) (not_le.2 hx1)
  obtain ⟨y, hy⟩ := surj p
  by_cases hyΩ : y ∈ Ω
  · apply hp
    rw [← hy]
    simp only [F, dif_pos hyΩ]
    exact Subtype.coe_prop _
  · by_cases h : ρ y = 0
    · rw [hF0 y h] at hy
      rw [hy, hp1] at h
      norm_num at h
    · apply hp
      rw [← hy]
      simp only [F, dif_neg hyΩ, if_neg h]
      exact q0.2

theorem A2 (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0)
    (brouwer : ∀ F : E3 → E3, Continuous F → (∃ R, ∀ x, R ≤ ‖x‖ → F x = x) → Function.Surjective F) :
    ConnectedSpace {x | x ∈ Ω ∧ g x = c} := by
  classical
  obtain ⟨b, hb0, hbc⟩ := exists_between hcc
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := H2.transport hΩ (hg.of_le (by norm_num)) hproper hb0 hc
  have hgc : ContinuousOn g Ω := hg.continuousOn
  have hgr : Continuous (fun x : Ω => g x) := continuousOn_iff_continuous_domRestrict.1 hgc
  have hdpos : 0 < c - b := sub_pos.2 hbc
  have hun : ∀ r, ∃ x ∈ Ω, r < g x := by
    intro r
    by_contra hcon
    have hle : ∀ x ∈ Ω, g x ≤ r := fun x hx => by
      by_contra h
      exact hcon ⟨x, hx, not_le.1 h⟩
    have e : Ω ∩ g ⁻¹' Iic r = Ω := inter_eq_left.2 hle
    have hk := hproper r
    rw [e] at hk
    have hne : Ω.Nonempty := by
      obtain ⟨x⟩ := (inferInstance : Nonempty Ω)
      exact ⟨x, x.2⟩
    have hu : Ω = univ := IsClopen.eq_univ ⟨hk.isClosed, hΩ⟩ hne
    rw [hu] at hk
    exact noncompact_univ E3 hk
  obtain ⟨xa, hxa, hxa'⟩ := hun c
  let S : Set E3 := {x | x ∈ Ω ∧ g x = c}
  have hneS : Nonempty S := ⟨⟨G xa c, hG1 xa hxa (hbc.le.trans hxa'.le) c hbc.le⟩⟩
  suffices hpre : PreconnectedSpace S from { toPreconnectedSpace := hpre, toNonempty := hneS }
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨s1, hs1⟩ := Set.nonempty_iff_ne_empty.2 hcon.1
  obtain ⟨s2, hs2⟩ := (Set.ne_univ_iff_exists_notMem s).1 hcon.2
  let T : Set E3 := {x | x ∈ Ω ∧ b ≤ g x}
  let ι : S → ℝ := fun x => if x ∈ s then 1 else 0
  have hι : Continuous ι := by
    refine Continuous.if (fun a ha => ?_) continuous_const continuous_const
    have : a ∈ frontier s := ha
    rw [hs.frontier_eq] at this
    exact absurd this (Set.notMem_empty a)
  have hι01 : ∀ x, ι x = 0 ∨ ι x = 1 := by
    intro x
    by_cases h : x ∈ s
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  let e : E3 → ℝ := fun x => if h : x ∈ T then ι ⟨G x c, hG1 x h.1 h.2 c hbc.le⟩ else 0
  have he : ∀ x (h : x ∈ T), e x = ι ⟨G x c, hG1 x h.1 h.2 c hbc.le⟩ := fun x h => dif_pos h
  have he01 : ∀ x, e x = 0 ∨ e x = 1 := by
    intro x
    by_cases h : x ∈ T
    · rw [he x h]; exact hι01 _
    · exact Or.inl (dif_neg h)
  have hTG : ∀ x ∈ T, ∀ t, b ≤ t → G x t ∈ T := fun x hx t ht =>
    ⟨(hG1 x hx.1 hx.2 t ht).1, by rw [(hG1 x hx.1 hx.2 t ht).2]; exact ht⟩
  have heG : ∀ x ∈ T, ∀ t, b ≤ t → e (G x t) = e x := by
    intro x hx t ht
    rw [he _ (hTG x hx t ht), he x hx]
    congr 1
    exact Subtype.ext (hG3 x hx.1 hx.2 t ht c hbc.le)
  have hec : ContinuousOn e T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun x : T => G x c) := by
      have := hG4.comp (f := fun x : T => ((x : E3), c)) (s := univ) (by fun_prop)
        (fun x _ => ⟨x.2.1, x.2.2, hbc.le⟩)
      exact continuousOn_univ.1 this
    have h2 := hι.comp (h1.subtype_mk (fun x : T => hG1 x x.2.1 x.2.2 c hbc.le))
    convert h2 using 1
    ext1 x
    exact he x x.2
  have hST : ∀ x : S, (x : E3) ∈ T := fun x => ⟨x.2.1, by rw [x.2.2]; exact hbc.le⟩
  have heS : ∀ x : S, e x = ι x := by
    intro x
    rw [he x (hST x)]
    congr 1
    apply Subtype.ext
    have := hG2 x x.2.1 (hST x).2
    rw [x.2.2] at this
    exact this
  have e1 : e s1 = 1 := by rw [heS]; exact if_pos hs1
  have e2 : e s2 = 0 := by rw [heS]; exact if_neg hs2
  let m : ℝ → ℝ := fun t => max 0 (min 1 ((t - b) / (c - b)))
  have hm : Continuous m := by fun_prop
  have hmb : m b = 0 := by simp [m]
  have hmc : ∀ t, c ≤ t → m t = 1 := by
    intro t ht
    have : 1 ≤ (t - b) / (c - b) := by rw [one_le_div hdpos]; linarith
    simp only [m, min_eq_left this]
    norm_num
  let Λ : E3 → ℝ := fun x => if x ∈ T then e x * m (g x) else 0
  have hΛT : ∀ x ∈ T, Λ x = e x * m (g x) := fun x hx => if_pos hx
  have hΛb : ∀ x, x ∈ Ω → g x ≤ b → Λ x = 0 := by
    intro x hx hxb
    by_cases h : x ∈ T
    · rw [hΛT x h, le_antisymm hxb h.2, hmb, mul_zero]
    · exact if_neg h
  have hΛc : ∀ x, x ∉ Ω ∩ g ⁻¹' Iic c → ∃ n : ℤ, Λ x = n := by
    intro x hx
    by_cases h : x ∈ T
    · have : c ≤ g x := by
        by_contra h'
        exact hx ⟨h.1, (not_le.1 h').le⟩
      rw [hΛT x h, hmc _ this, mul_one]
      rcases he01 x with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨0, by rw [show Λ x = 0 from if_neg h]; simp⟩
  have hΛon : ContinuousOn Λ Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := continuous_if_le (f := fun _ : Ω => b) (g := fun x : Ω => g x)
      (f' := fun x : Ω => e x * m (g x)) (g' := fun _ : Ω => (0 : ℝ)) continuous_const hgr
      ((hec.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)).mul
        (hm.comp hgr).continuousOn) continuousOn_const
      (fun x hx => by rw [← hx, hmb, mul_zero])
    convert h using 1
    ext1 x
    simp only [Set.domRestrict_apply, Λ, T, Set.mem_ofPred_eq, x.2, true_and]
  have hcl := (hproper c).isClosed
  have hint : ∀ t : ℝ, ((t : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, t = n := by
    intro t
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; simp⟩
  have hq : Continuous (fun x => ((Λ x : ℝ) : AddCircle (1 : ℝ))) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ Ω
    · exact (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp (hΛon.continuousAt (hΩ.mem_nhds hp))
    · have hev : ∀ᶠ x in 𝓝 p, x ∉ Ω ∩ g ⁻¹' Iic c :=
        hcl.isOpen_compl.eventually_mem (fun h => hp h.1)
      have : (fun _ => (0 : AddCircle (1 : ℝ))) =ᶠ[𝓝 p] fun x => ((Λ x : ℝ) : AddCircle (1 : ℝ)) := by
        filter_upwards [hev] with x hx
        exact ((hint _).2 (hΛc x hx)).symm
      exact continuousAt_const.congr this
  let x0 : E3 := G s1 b
  have hx0 := hG1 s1 (hST s1).1 (hST s1).2 b le_rfl
  obtain ⟨Q, ⟨hQ0, hQq⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (⟨_, hq⟩ : C(E3, AddCircle (1 : ℝ))) x0 (0 : ℝ) (by
      show ((0 : ℝ) : AddCircle (1 : ℝ)) = ((Λ x0 : ℝ) : AddCircle (1 : ℝ))
      rw [hΛb x0 hx0.1 hx0.2.le])
  have hQΛ : ∀ x, ∃ n : ℤ, Q x - Λ x = n := by
    intro x
    rw [← hint]
    have : ((Q x : ℝ) : AddCircle (1 : ℝ)) = ((Λ x : ℝ) : AddCircle (1 : ℝ)) := congrFun hQq x
    rw [AddCircle.coe_sub, this, sub_self]
  have hQc : Continuous Q := Q.continuous
  have hKb : IsPreconnected {x | x ∈ Ω ∧ g x ≤ b} := by
    have h := continuous_if_le (f := fun x : Ω => g x) (g := fun _ : Ω => b)
      (f' := fun x : Ω => (x : E3)) (g' := fun x : Ω => G x b) hgr continuous_const
      continuous_subtype_val.continuousOn
      (hG4.comp (f := fun x : Ω => ((x : E3), b)) (by fun_prop) (fun x hx => ⟨x.2, hx, le_rfl⟩))
      (fun x hx => by
        have := hG2 x x.2 hx.ge
        rw [hx] at this
        exact this.symm)
    have h2 := isPreconnected_range h
    convert h2 using 1
    ext x
    constructor
    · exact fun hx => ⟨⟨x, hx.1⟩, if_pos hx.2⟩
    · rintro ⟨y, rfl⟩
      by_cases h : g y ≤ b
      · simp only [if_pos h]; exact ⟨y.2, h⟩
      · simp only [if_neg h]
        have := hG1 y y.2 (not_le.1 h).le b le_rfl
        exact ⟨this.1, this.2.le⟩
  have hQb : ∀ x ∈ Ω, g x ≤ b → Q x = 0 := by
    intro x hx hxb
    rw [← hQ0]
    refine intconst _ hKb Q hQc.continuousOn (fun y hy => ?_) x x0 ⟨hx, hxb⟩ ⟨hx0.1, hx0.2.le⟩
    obtain ⟨n, hn⟩ := hQΛ y
    exact ⟨n, by rw [← hn, hΛb y hy.1 hy.2, sub_zero]⟩
  have hQT : ∀ x ∈ T, Q x = e x * m (g x) := by
    intro x hx
    have hval : ∀ t, b ≤ t → Λ (G x t) = e x * m t := by
      intro t ht
      rw [hΛT _ (hTG x hx t ht), heG x hx t ht, (hG1 x hx.1 hx.2 t ht).2]
    have hco : ContinuousOn (fun t => G x t) (Ici b) :=
      hG4.comp (f := fun t : ℝ => (x, t)) (by fun_prop) (fun t ht => ⟨hx.1, hx.2, ht⟩)
    have h := intconst (Ici b) isPreconnected_Ici (fun t => Q (G x t) - e x * m t)
      ((hQc.comp_continuousOn hco).sub (by fun_prop))
      (fun t ht => by
        obtain ⟨n, hn⟩ := hQΛ (G x t)
        exact ⟨n, by rw [← hn, hval t ht]⟩) (g x) b hx.2 self_mem_Ici
    have h3 := hG1 x hx.1 hx.2 b le_rfl
    rw [hG2 x hx.1 hx.2, hmb, hQb _ h3.1 h3.2.le] at h
    linarith
  have hQi : ∀ x, x ∉ Ω ∩ g ⁻¹' Iic c → ∃ n : ℤ, Q x = n := by
    intro x hx
    obtain ⟨n, hn⟩ := hQΛ x
    obtain ⟨k, hk⟩ := hΛc x hx
    exact ⟨n + k, by push_cast; linarith⟩
  have habs : ∀ n : ℤ, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := by
    intro n hn
    exact_mod_cast Int.one_le_abs hn
  obtain ⟨R0, hR0⟩ := (hproper c).isBounded.exists_norm_le
  have hout : ∀ x : E3, max R0 0 + 1 ≤ ‖x‖ → x ∉ Ω ∩ g ⁻¹' Iic c := by
    intro x hx h
    have h1 := hR0 x h
    have h2 := le_max_left R0 0
    linarith
  have hRpos : 0 < max R0 0 + 1 := by
    have := le_max_right R0 0
    linarith
  let y0 : E3 := EuclideanSpace.single 0 (max R0 0 + 1)
  have hy0 : max R0 0 + 1 ≤ ‖y0‖ := by
    have : ‖y0‖ = ‖max R0 0 + 1‖ := by simp [y0]
    rw [this]; exact le_abs_self _
  have hQout : ∀ x : E3, max R0 0 + 1 ≤ ‖x‖ → Q x = Q y0 := fun x hx =>
    intconst _ (outside _ hRpos) Q hQc.continuousOn (fun y hy => hQi y (hout y hy)) x y0 hx hy0
  have hfar : ∀ x ∈ T, ∀ r, ∃ y ∈ Ω, r < g y ∧ Q y = e x := by
    intro x hx r
    have ht : c ≤ max c (r + 1) := le_max_left _ _
    have h1 := hG1 x hx.1 hx.2 (max c (r + 1)) (hbc.le.trans ht)
    refine ⟨G x (max c (r + 1)), h1.1, ?_, ?_⟩
    · rw [h1.2]
      have := le_max_right c (r + 1)
      linarith
    · rw [hQT _ (hTG x hx _ (hbc.le.trans ht)), heG x hx _ (hbc.le.trans ht), h1.2, hmc _ ht, mul_one]
  by_cases hN : Q y0 = 0
  · refine core Ω hΩ hctr g hgc c hcl (fun x => min 1 |Q x|) (by fun_prop)
      (fun x => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩) ?_
      ⟨max R0 0 + 1, fun x hx => by simp [hQout x hx, hN]⟩ ?_ brouwer
    · intro x hx
      obtain ⟨n, hn⟩ := hQi x hx
      by_cases h : n = 0
      · left; simp [hn, h]
      · right; simp only [hn]; exact min_eq_left (habs n h)
    · intro r
      obtain ⟨y, hy, hy1, hy2⟩ := hfar s1 (hST s1) r
      exact ⟨y, hy, hy1, by simp [hy2, e1]⟩
  · refine core Ω hΩ hctr g hgc c hcl (fun x => max 0 (1 - |Q x|)) (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (Q x)])⟩) ?_
      ⟨max R0 0 + 1, fun x hx => ?_⟩ ?_ brouwer
    · intro x hx
      obtain ⟨n, hn⟩ := hQi x hx
      by_cases h : n = 0
      · right; simp [hn, h]
      · left; simp only [hn]; exact max_eq_left (by linarith [habs n h])
    · obtain ⟨n, hn⟩ := hQi y0 (hout y0 hy0)
      have h : n ≠ 0 := by
        rintro rfl
        exact hN (by rw [hn]; simp)
      simp only [hQout x hx, hn]
      exact max_eq_left (by linarith [habs n h])
    · intro r
      obtain ⟨y, hy, hy1, hy2⟩ := hfar s2 (hST s2) r
      exact ⟨y, hy, hy1, by simp [hy2, e2]⟩

end HA2

namespace H6
open MF
open scoped NNReal Manifold ContDiff

theorem global_flow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : F → F} {K L : ℝ≥0} (hV : LipschitzWith K V) (hL : ∀ x, ‖V x‖ ≤ L) :
    ∃ Φ : ℝ → F → F, Continuous (fun p : ℝ × F => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) ∧
      ∀ s t x, Φ (s + t) x = Φ s (Φ t x) := by
  choose α h1 h2 using fun n : ℕ => H2.box_flow hV hL (n : ℝ≥0)
  simp only [NNReal.coe_natCast, mem_closedBall_zero_iff] at h1 h2
  have hag : ∀ (n m : ℕ) x t, ‖x‖ + |t| < n → ‖x‖ + |t| < m → α n (x, t) = α m (x, t) := by
    intro n m x t hn hm
    have h0 := norm_nonneg x
    have h3 := abs_nonneg t
    have hsub : ∀ k : ℕ, ‖x‖ + |t| < k → ∀ u ∈ uIcc 0 t, u ∈ Ioo (-(k : ℝ)) k := by
      intro k hk u hu
      have h4 := abs_le.1 (le_refl |t|)
      rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2, h4.1, h4.2]
    exact H2.ode_unique hV (α := fun u => α n (x, u)) (β := fun u => α m (x, u)) (s := 0) (t := t)
      (fun u hu => (h1 n x (by linarith)).2 u (hsub n hn u hu))
      (fun u hu => (h1 m x (by linarith)).2 u (hsub m hm u hu))
      (by simp only [(h1 n x (by linarith)).1, (h1 m x (by linarith)).1])
  let Φ : ℝ → F → F := fun t x => α (⌊‖x‖ + |t|⌋₊ + 1) (x, t)
  have hΦ : ∀ (n : ℕ) x t, ‖x‖ + |t| < n → Φ t x = α n (x, t) := by
    intro n x t hn
    refine hag _ n x t ?_ hn
    push_cast
    exact Nat.lt_floor_add_one _
  have hin : ∀ (n : ℕ) (x : F) (t : ℝ), ‖x‖ + |t| < n → ‖x‖ < n ∧ t ∈ Ioo (-(n : ℝ)) n := by
    intro n x t hn
    refine ⟨by linarith [abs_nonneg t], abs_lt.1 (by linarith [norm_nonneg x])⟩
  have hder : ∀ x t, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t := by
    intro x t
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ + |t|)
    have hev : (fun s => Φ s x) =ᶠ[𝓝 t] fun s => α n (x, s) := by
      have : ∀ᶠ s in 𝓝 t, ‖x‖ + |s| < n :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hn
      filter_upwards [this] with s hs using hΦ n x s hs
    rw [hΦ n x t hn]
    exact HasDerivAt.congr_of_eventuallyEq
      ((h1 n x (hin n x t hn).1.le).2 t (hin n x t hn).2) hev
  have hz : ∀ x, Φ 0 x = x := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ + |(0 : ℝ)|)
    rw [hΦ n x 0 hn]
    exact (h1 n x (hin n x 0 hn).1.le).1
  refine ⟨Φ, ?_, hz, hder, ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ + |t|)
    have hev : (fun p : ℝ × F => Φ p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => α n (p.2, p.1) := by
      have : ∀ᶠ p : ℝ × F in 𝓝 (t, x), ‖p.2‖ + |p.1| < n :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hn
      filter_upwards [this] with p hp using hΦ n p.2 p.1 hp
    refine ContinuousAt.congr ?_ hev.symm
    have hmem : closedBall (0 : F) n ×ˢ Icc (-(n : ℝ)) n ∈ 𝓝 (x, t) :=
      prod_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hin n x t hn).1))
        (Icc_mem_nhds (hin n x t hn).2.1 (hin n x t hn).2.2)
    exact ContinuousAt.comp (f := fun p : ℝ × F => (p.2, p.1)) (x := (t, x))
      ((h2 n).continuousAt hmem) (by fun_prop)
  · intro s t x
    exact H2.ode_unique hV (α := fun u => Φ (u + t) x) (β := fun u => Φ u (Φ t x)) (s := 0) (t := s)
      (fun u _ => (hder x (u + t)).comp_add_const u t) (fun u _ => hder _ u) (by simp [hz])

/-- The linear model field transported to the level set. -/
noncomputable def Vl {Ω : Set E3} {g : E3 → ℝ} {c : ℝ} {u : E3} (L : Loc Ω g c u) (i : L.I)
    (x : E3) : E3 :=
  fderiv ℝ (L.F i).symm (L.F i x) (L.a i * (L.F i x).1, L.b i * (L.F i x).2.1, 0)

section local_field
variable {Ω : Set E3} {g : E3 → ℝ} {c : ℝ} {u : E3} (L : Loc Ω g c u) (i : L.I)

theorem Vl_smooth : ContDiffOn ℝ 1 (Vl L i) (L.F i).source := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ (L.F i).symm) (L.F i).target :=
    (L.smooth_symm i).fderiv_of_isOpen (L.F i).open_target (by norm_num)
  have h2 : ContDiffOn ℝ 1 (L.F i) (L.F i).source := (L.smooth i).of_le (by norm_num)
  exact (h1.comp h2 fun x hx => (L.F i).map_source hx).clm_apply
    ((contDiffOn_const.mul h2.fst).prodMk
      ((contDiffOn_const.mul h2.snd.fst).prodMk contDiffOn_const))

theorem Vl_tangent (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 4 g Ω) {x : E3}
    (hx : x ∈ (L.F i).source) : fderiv ℝ g x (Vl L i x) = 0 := by
  have hy := (L.F i).map_source hx
  have h1 : HasFDerivAt (L.F i).symm (fderiv ℝ (L.F i).symm (L.F i x)) (L.F i x) :=
    (((L.smooth_symm i).contDiffAt ((L.F i).open_target.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g x) ((L.F i).symm (L.F i x)) := by
    rw [(L.F i).left_inv hx]
    exact ((hg.contDiffAt (hΩ.mem_nhds ((L.src i).2 hx))).differentiableAt
      (by norm_num)).hasFDerivAt
  have h3 := h2.comp (L.F i x) h1
  have h4 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (L.F i x) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h5 : (g ∘ (L.F i).symm) =ᶠ[𝓝 (L.F i x)] fun y => y.2.2 := by
    filter_upwards [(L.F i).open_target.mem_nhds hy] with y hy
    rw [Function.comp_apply, ← L.Fg i _ ((L.F i).map_target hy), (L.F i).right_inv hy]
  have h6 := h3.unique (h4.congr_of_eventuallyEq h5)
  exact DFunLike.congr_fun h6 (L.a i * (L.F i x).1, L.b i * (L.F i x).2.1, 0)

theorem Vl_desc {x : E3} (hx : x ∈ (L.F i).source) (hgx : g x = c) (hne : x ≠ L.p i) :
    inner ℝ u (Vl L i x) < 0 := by
  refine L.desc i _ ((L.F i).map_source hx) ((L.Fg i x hx).trans hgx) fun h => hne ?_
  refine (L.F i).injOn hx (L.src i).1 ?_
  rw [L.F0]
  exact Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 ((L.Fg i x hx).trans hgx))

end local_field

/-- The gradient, written in an orthonormal basis. -/
noncomputable def gr (e : OrthonormalBasis (Fin 3) ℝ E3) (g : E3 → ℝ) (x : E3) : E3 :=
  ∑ j, fderiv ℝ g x (e j) • e j

theorem inner_gr (e : OrthonormalBasis (Fin 3) ℝ E3) (g : E3 → ℝ) (x w : E3) :
    inner ℝ (gr e g x) w = fderiv ℝ g x w := by
  have h := congrArg (fderiv ℝ g x) (e.sum_repr' w)
  rw [← h, gr, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The tangential part of the downward direction. -/
noncomputable def Tg (e : OrthonormalBasis (Fin 3) ℝ E3) (g : E3 → ℝ) (u x : E3) : E3 :=
  fderiv ℝ g x u • gr e g x - fderiv ℝ g x (gr e g x) • u

theorem Tg_tangent (e : OrthonormalBasis (Fin 3) ℝ E3) (g : E3 → ℝ) (u x : E3) :
    fderiv ℝ g x (Tg e g u x) = 0 := by
  rw [Tg, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem Tg_smooth (e : OrthonormalBasis (Fin 3) ℝ E3) {g : E3 → ℝ} (u : E3) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 4 g Ω) : ContDiffOn ℝ 1 (Tg e g u) Ω := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ g) Ω := hg.fderiv_of_isOpen hΩ (by norm_num)
  have hn : ContDiffOn ℝ 1 (gr e g) Ω :=
    ContDiffOn.sum fun j _ => (hd.clm_apply contDiffOn_const).smul contDiffOn_const
  exact ((hd.clm_apply contDiffOn_const).smul hn).sub ((hd.clm_apply hn).smul contDiffOn_const)

theorem Tg_desc (e : OrthonormalBasis (Fin 3) ℝ E3) {g : E3 → ℝ} {u x : E3} (hu : u ≠ 0)
    (hd : fderiv ℝ g x ≠ 0) (hcr : ¬ ∃ r : ℝ, ∀ w, fderiv ℝ g x w = r * inner ℝ u w) :
    inner ℝ u (Tg e g u x) < 0 := by
  by_contra hneg
  have hneg := not_lt.1 hneg
  have hq : 0 ≤ fderiv ℝ g x (gr e g x) := by
    rw [← inner_gr e]
    exact real_inner_self_nonneg
  have h1 : inner ℝ (Tg e g u x) (Tg e g u x) =
      fderiv ℝ g x u * fderiv ℝ g x (Tg e g u x) -
        fderiv ℝ g x (gr e g x) * inner ℝ u (Tg e g u x) := by
    rw [← inner_gr e g x (Tg e g u x)]
    conv_lhs => rw [Tg, inner_sub_left, inner_smul_left, inner_smul_left]
    rfl
  rw [Tg_tangent, mul_zero, zero_sub] at h1
  have h2 : Tg e g u x = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 (le_antisymm ?_ real_inner_self_nonneg)
    rw [h1]
    exact neg_nonpos.2 (mul_nonneg hq hneg)
  have h3 : fderiv ℝ g x u • gr e g x = fderiv ℝ g x (gr e g x) • u := sub_eq_zero.1 h2
  have hq0 : fderiv ℝ g x (gr e g x) ≠ 0 := by
    intro h0
    rw [← inner_gr e, inner_self_eq_zero] at h0
    refine hd (ContinuousLinearMap.ext fun w => ?_)
    rw [← inner_gr e, h0, inner_zero_left]
    rfl
  have hu0 : fderiv ℝ g x u ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h3
    exact (smul_ne_zero hq0 hu) h3.symm
  refine hcr ⟨fderiv ℝ g x (gr e g x) / fderiv ℝ g x u, fun w => ?_⟩
  have h4 := congrArg (fun v => inner ℝ v w) h3
  simp only [inner_smul_left, inner_gr] at h4
  rw [div_mul_eq_mul_div, eq_div_iff hu0, mul_comm]
  exact h4

theorem field (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (c : ℝ)
    (hcpt : IsCompact {x | x ∈ Ω ∧ g x = c}) (hreg : ∀ x ∈ Ω, g x = c → fderiv ℝ g x ≠ 0)
    (u : E3) (hu : u ≠ 0) (L : Loc Ω g c u) :
    ∃ (V : E3 → E3) (r : L.I → ℝ), ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ (∀ i, 0 < r i) ∧
      (∀ i, ∀ x ∈ closedBall (L.p i) (r i), V x = Vl L i x) ∧
      (∀ x ∈ Ω, fderiv ℝ g x (V x) = 0) ∧ (∀ x, x ∉ Ω → V x = 0) ∧
      (∀ x ∈ Ω, g x = c → (∀ i, x ≠ L.p i) → inner ℝ u (V x) < 0) := by
  have := L.fin
  obtain ⟨K, hK, hSK, hKΩ⟩ := exists_compact_between hcpt hΩ fun x hx => hx.1
  obtain ⟨U, hU, hUd⟩ := (finite_range L.p).t2_separation
  have hex : ∀ i, ∃ r : ℝ, 0 < r ∧
      closedBall (L.p i) r ⊆ (L.F i).source ∩ interior K ∩ U (L.p i) := fun i =>
    Metric.nhds_basis_closedBall.mem_iff.1
      ((((L.F i).open_source.inter isOpen_interior).inter (hU _).2).mem_nhds
        ⟨⟨(L.src i).1, hSK (L.pmem i)⟩, (hU _).1⟩)
  choose r hr hrs using hex
  have hdisj : ∀ i j x, x ∈ closedBall (L.p i) (r i) → x ∈ closedBall (L.p j) (r j) → i = j := by
    intro i j x hi hj
    by_contra hij
    exact Set.disjoint_left.1 (hUd (mem_range_self i) (mem_range_self j) (L.pinj.ne hij))
      (hrs i hi).2 (hrs j hj).2
  let e : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let t : E3 → Set E3 := fun x => {v | (∀ i, x ∈ closedBall (L.p i) (r i) → v = Vl L i x) ∧
    (x ∈ Ω → fderiv ℝ g x v = 0) ∧
    (x ∈ Ω → g x = c → (∀ i, x ≠ L.p i) → inner ℝ u v < 0) ∧ (x ∉ K → v = 0)}
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨fun i hi => ?_, fun hx => ?_, fun hx hgx hne => ?_, fun hx => ?_⟩
    · rw [hv.1 i hi, hw.1 i hi, ← add_smul, hab, one_smul]
    · rw [map_add, map_smul, map_smul, hv.2.1 hx, hw.2.1 hx, smul_zero, smul_zero, add_zero]
    · have h1 := hv.2.2.1 hx hgx hne
      have h2 := hw.2.2.1 hx hgx hne
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]
        linarith
      · linarith [mul_neg_of_pos_of_neg h h1, mul_nonpos_of_nonneg_of_nonpos hb h2.le]
    · rw [hv.2.2.2 hx, hw.2.2.2 hx, smul_zero, smul_zero, add_zero]
  have hW : IsClosed (⋃ i, closedBall (L.p i) (r i)) :=
    isClosed_iUnion_of_finite fun i => isClosed_closedBall
  have hloc : ∀ x : E3, ∃ N ∈ 𝓝 x, ∃ G : E3 → E3,
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 G N ∧ ∀ y ∈ N, G y ∈ t y := by
    intro x
    by_cases hx : ∃ i, x ∈ closedBall (L.p i) (r i)
    · obtain ⟨i, hi⟩ := hx
      have hC : IsClosed (⋃ j : {j // j ≠ i}, closedBall (L.p j) (r j)) :=
        isClosed_iUnion_of_finite fun j => isClosed_closedBall
      refine ⟨(L.F i).source ∩ interior K ∩ (⋃ j : {j // j ≠ i}, closedBall (L.p j) (r j))ᶜ,
        (((L.F i).open_source.inter isOpen_interior).inter hC.isOpen_compl).mem_nhds
          ⟨(hrs i hi).1, fun h => ?_⟩, Vl L i,
        ((Vl_smooth L i).mono fun y hy => hy.1.1).contMDiffOn, fun y hy => ⟨fun j hj => ?_,
          fun _ => Vl_tangent L i hΩ hg hy.1.1, fun _ hgy hne => Vl_desc L i hy.1.1 hgy (hne i),
          fun hyK => absurd (interior_subset hy.1.2) hyK⟩⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact j.2 (hdisj _ _ x hj hi)
      · by_cases hji : j = i
        · rw [hji]
        · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hy.2
    · have hxW : x ∈ (⋃ i, closedBall (L.p i) (r i))ᶜ := fun h => hx (mem_iUnion.1 h)
      by_cases hS : x ∈ Ω ∧ g x = c
      · refine ⟨interior K ∩ (⋃ i, closedBall (L.p i) (r i))ᶜ,
          (isOpen_interior.inter hW.isOpen_compl).mem_nhds ⟨hSK hS, hxW⟩, Tg e g u,
          ((Tg_smooth e u hΩ hg).mono fun y hy => hKΩ (interior_subset hy.1)).contMDiffOn,
          fun y hy => ⟨fun j hj => absurd (mem_iUnion.2 ⟨j, hj⟩) hy.2,
            fun _ => Tg_tangent e g u y, fun hyΩ hgy hne => ?_,
            fun hyK => absurd (interior_subset hy.1) hyK⟩⟩
        refine Tg_desc e hu (hreg y hyΩ hgy) fun h => ?_
        obtain ⟨i, hi⟩ := L.crit y hyΩ hgy h
        exact hne i hi
      · refine ⟨{x | x ∈ Ω ∧ g x = c}ᶜ ∩ (⋃ i, closedBall (L.p i) (r i))ᶜ,
          (hcpt.isClosed.isOpen_compl.inter hW.isOpen_compl).mem_nhds ⟨hS, hxW⟩, fun _ => 0,
          contMDiffOn_const, fun y hy => ⟨fun j hj => absurd (mem_iUnion.2 ⟨j, hj⟩) hy.2,
            fun _ => map_zero _, fun hyΩ hgy _ => absurd ⟨hyΩ, hgy⟩ hy.1, fun _ => rfl⟩⟩
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := 1) 𝓘(ℝ, E3) hconv hloc
  exact ⟨G, r, G.contMDiff.contDiff, HasCompactSupport.intro hK fun x hx => (hG x).2.2.2 hx, hr,
    fun i x hx => (hG x).1 i hx, fun x hx => (hG x).2.1 hx,
    fun x hx => (hG x).2.2.2 fun h => hx (hKΩ h), fun x hx => (hG x).2.2.1 hx⟩

theorem exp_mid {a s t x : ℝ} (hs : s ∈ uIcc 0 t) (h0 : |x| < 1) (h1 : |Real.exp (a * t) * x| < 1) :
    |Real.exp (a * s) * x| < 1 := by
  rw [abs_mul, Real.abs_exp] at h1 ⊢
  have hx := abs_nonneg x
  have h : a * s ≤ 0 ∨ a * s ≤ a * t := by
    rcases mem_uIcc.1 hs with h | h <;> rcases le_total a 0 with ha | ha
    · left; nlinarith [h.1, h.2]
    · right; nlinarith [h.1, h.2]
    · right; nlinarith [h.1, h.2]
    · left; nlinarith [h.1, h.2]
  rcases h with h | h
  · have := Real.exp_le_one_iff.2 h
    nlinarith [Real.exp_pos (a * s)]
  · have := Real.exp_le_exp.2 h
    nlinarith

theorem B2 (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (c : ℝ)
    (hcpt : IsCompact {x | x ∈ Ω ∧ g x = c}) (hreg : ∀ x ∈ Ω, g x = c → fderiv ℝ g x ≠ 0)
    (u : E3) (hu : u ≠ 0) (L : Loc Ω g c u) :
    ∃ Y : Sys {x | x ∈ Ω ∧ g x = c}, ∀ i, ContDiffOn ℝ 1 (fun z => (Y.χ i z : E3)) box ∧
      ∀ z ∈ box, Function.Injective (fderiv ℝ (fun z => (Y.χ i z : E3)) z) := by
  classical
  obtain ⟨V, r, hV1, hVc, hr, hVl, hVt, hV0, hVd⟩ := field Ω hΩ g hg c hcpt hreg u hu L
  obtain ⟨K, hK⟩ := hV1.lipschitzWith_of_hasCompactSupport hVc one_ne_zero
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuous hV1.continuous
  obtain ⟨Φ, hΦc, hΦ0, hΦd, hΦa⟩ := global_flow hK (L := C.toNNReal)
    (fun x => (hC x).trans (Real.le_coe_toNNReal C))
  have hfix : ∀ y, V y = 0 → ∀ t, Φ t y = y := by
    intro y hy t
    refine H2.ode_unique hK (α := fun s => Φ s y) (β := fun _ => y) (s := 0) (t := t)
      (fun s _ => hΦd y s) (fun s _ => ?_) (hΦ0 y)
    simp only [hy]
    exact hasDerivAt_const s y
  have hinv : ∀ t x, Φ (-t) (Φ t x) = x := fun t x => by rw [← hΦa, neg_add_cancel, hΦ0]
  have hΩs : ∀ x ∈ Ω, ∀ t, Φ t x ∈ Ω := by
    intro x hx t
    by_contra hn
    have h1 := hfix _ (hV0 _ hn) (-t)
    rw [hinv] at h1
    exact hn (by rw [← h1]; exact hx)
  have hgs : ∀ x ∈ Ω, ∀ t, g (Φ t x) = g x := by
    intro x hx t
    have hd : ∀ s, HasDerivAt (fun s => g (Φ s x)) 0 s := by
      intro s
      have hf := ((hg.contDiffAt (hΩ.mem_nhds (hΩs x hx s))).differentiableAt
        (by norm_num)).hasFDerivAt
      exact (hf.comp_hasDerivAt s (hΦd x s)).congr_deriv (hVt _ (hΩs x hx s))
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa only [hΦ0] using this
  have hVp : ∀ i, V (L.p i) = 0 := by
    intro i
    rw [hVl i _ (mem_closedBall_self (hr i).le), Vl, L.F0]
    simp only [mul_zero]
    exact map_zero (fderiv ℝ (L.F i).symm (0, 0, c))
  have hex : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ × ℝ, |z.1| ≤ δ → |z.2| ≤ δ →
      ((z.1, z.2, c) : ℝ × ℝ × ℝ) ∈ (L.F i).target ∧
        (L.F i).symm (z.1, z.2, c) ∈ closedBall (L.p i) (r i) := by
    intro i
    have h0 : ((0, 0, c) : ℝ × ℝ × ℝ) ∈ (L.F i).target := by
      rw [← L.F0 i]
      exact (L.F i).map_source (L.src i).1
    have h1 : (L.F i).symm (0, 0, c) = L.p i := by
      rw [← L.F0 i]
      exact (L.F i).left_inv (L.src i).1
    have h2 : ∀ᶠ y in 𝓝 ((0, 0, c) : ℝ × ℝ × ℝ), y ∈ (L.F i).target ∧
        (L.F i).symm y ∈ closedBall (L.p i) (r i) := by
      have h3 : ∀ᶠ y in 𝓝 ((0, 0, c) : ℝ × ℝ × ℝ), y ∈ (L.F i).target :=
        (L.F i).open_target.mem_nhds h0
      have h4 : closedBall (L.p i) (r i) ∈ 𝓝 ((L.F i).symm (0, 0, c)) := by
        rw [h1]
        exact closedBall_mem_nhds _ (hr i)
      exact h3.and (((L.F i).continuousAt_symm h0).eventually h4)
    have h3 : Tendsto (fun z : ℝ × ℝ => ((z.1, z.2, c) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0, c)) := by
      have : Continuous fun z : ℝ × ℝ => ((z.1, z.2, c) : ℝ × ℝ × ℝ) := by fun_prop
      exact this.tendsto 0
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h3.eventually h2)
    refine ⟨δ, hδ, fun z h4 h5 => hb ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le h4 h5
  choose δ hδ hbox using hex
  let χE : L.I → ℝ × ℝ → E3 := fun i z => (L.F i).symm (δ i * z.1, δ i * z.2, c)
  have hbd : ∀ z ∈ box, |z.1| < 1 ∧ |z.2| < 1 := fun z hz => ⟨abs_lt.2 hz.1, abs_lt.2 hz.2⟩
  have hbo : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hin : ∀ i, ∀ z ∈ box, ((δ i * z.1, δ i * z.2, c) : ℝ × ℝ × ℝ) ∈ (L.F i).target ∧
      χE i z ∈ closedBall (L.p i) (r i) := by
    intro i z hz
    refine hbox i (δ i * z.1, δ i * z.2) ?_ ?_
    · rw [abs_mul, abs_of_pos (hδ i)]
      nlinarith [(hbd z hz).1, hδ i]
    · rw [abs_mul, abs_of_pos (hδ i)]
      nlinarith [(hbd z hz).2, hδ i]
  have hFχ : ∀ i, ∀ z ∈ box, L.F i (χE i z) = (δ i * z.1, δ i * z.2, c) := fun i z hz =>
    (L.F i).right_inv (hin i z hz).1
  have hsrc : ∀ i, ∀ z ∈ box, χE i z ∈ (L.F i).source := fun i z hz =>
    (L.F i).map_target (hin i z hz).1
  have hχS : ∀ i, ∀ z ∈ box, χE i z ∈ {x | x ∈ Ω ∧ g x = c} := fun i z hz =>
    ⟨(L.src i).2 (hsrc i z hz), by rw [← L.Fg i _ (hsrc i z hz), hFχ i z hz]⟩
  let χ : L.I → ℝ × ℝ → {x | x ∈ Ω ∧ g x = c} := fun i z =>
    if h : χE i z ∈ {x | x ∈ Ω ∧ g x = c} then ⟨χE i z, h⟩ else ⟨L.p i, L.pmem i⟩
  have hχ : ∀ i, ∀ z ∈ box, (χ i z : E3) = χE i z := fun i z hz => by
    simp only [χ]
    rw [dif_pos (hχS i z hz)]
  have hsm : ∀ i, ContDiffOn ℝ 1 (χE i) box := by
    intro i
    have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => ((δ i * z.1, δ i * z.2, c) : ℝ × ℝ × ℝ) := by fun_prop
    exact ((L.smooth_symm i).of_le (by norm_num)).comp h1.contDiffOn fun z hz => (hin i z hz).1
  have hb0 : (0 : ℝ × ℝ) ∈ box := by simp [box]
  have hemb : ∀ i, IsOpenEmbedding (fun z : box => χ i z) := by
    intro i
    have hval : ∀ z : box, ((χ i z : {x | x ∈ Ω ∧ g x = c}) : E3) = χE i z := fun z => hχ i z z.2
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuous_induced_rng.2 ?_
      have h1 : Continuous fun z : box => χE i z := (hsm i).continuousOn.domRestrict
      exact h1.congr fun z => (hval z).symm
    · intro z w hzw
      have h1 : χE i z = χE i w := by
        rw [← hval z, ← hval w]
        exact congrArg Subtype.val hzw
      have h2 := congrArg (L.F i) h1
      rw [hFχ i z z.2, hFχ i w w.2] at h2
      have h3 := mul_left_cancel₀ (hδ i).ne' (congrArg Prod.fst h2)
      have h4 := mul_left_cancel₀ (hδ i).ne' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2)
      exact Subtype.ext (Prod.ext h3 h4)
    · intro U hU
      obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
      let q : E3 → ℝ × ℝ := fun x => ((L.F i x).1 / δ i, (L.F i x).2.1 / δ i)
      have hq : ContinuousOn q (L.F i).source :=
        ((L.F i).continuousOn.fst.div_const _).prodMk ((L.F i).continuousOn.snd.fst.div_const _)
      have ho := (hq.isOpen_inter_preimage (L.F i).open_source (hU'.inter hbo)).preimage
        (continuous_subtype_val (p := fun x => x ∈ {x | x ∈ Ω ∧ g x = c}))
      convert ho using 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 : q (χE i z) = z := by
          simp only [q, hFχ i z z.2]
          exact Prod.ext (mul_div_cancel_left₀ _ (hδ i).ne') (mul_div_cancel_left₀ _ (hδ i).ne')
        refine ⟨?_, ?_⟩
        · rw [hval z]
          exact hsrc i z z.2
        · rw [mem_preimage, hval z, h1]
          exact ⟨hz, z.2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨q x, h3⟩, h2, Subtype.ext ?_⟩
        rw [hval]
        have h4 : ((δ i * (q x).1, δ i * (q x).2, c) : ℝ × ℝ × ℝ) = L.F i x := by
          refine Prod.ext (mul_div_cancel₀ _ (hδ i).ne') (Prod.ext (mul_div_cancel₀ _ (hδ i).ne') ?_)
          exact (x.2.2.symm.trans (L.Fg i x h1).symm)
        change (L.F i).symm (δ i * (q x).1, δ i * (q x).2, c) = x
        rw [h4, (L.F i).left_inv h1]
  have hflow : ∀ i z t, z ∈ box → lin (L.a i) (L.b i) t z ∈ box →
      Φ t (χE i z) = χE i (lin (L.a i) (L.b i) t z) := by
    intro i z t hz hz'
    have hmid : ∀ s ∈ uIcc 0 t, lin (L.a i) (L.b i) s z ∈ box := fun s hs =>
      ⟨abs_lt.1 (exp_mid hs (hbd z hz).1 (hbd _ hz').1),
        abs_lt.1 (exp_mid hs (hbd z hz).2 (hbd _ hz').2)⟩
    refine H2.ode_unique hK (α := fun s => Φ s (χE i z))
      (β := fun s => χE i (lin (L.a i) (L.b i) s z)) (s := 0) (t := t) (fun s _ => hΦd _ s)
      (fun s hs => ?_) ?_
    · have e : ∀ a x : ℝ, HasDerivAt (fun s => δ i * (Real.exp (a * s) * x))
          (a * (δ i * (Real.exp (a * s) * x))) s := by
        intro a x
        refine ((((hasDerivAt_id s).const_mul a).exp.mul_const x).const_mul (δ i)).congr_deriv ?_
        simp only [id, mul_one]
        ring
      have h1 := (e (L.a i) z.1).prodMk ((e (L.b i) z.2).prodMk (hasDerivAt_const s c))
      have h2 := (((L.smooth_symm i).contDiffAt ((L.F i).open_target.mem_nhds
        (hin i _ (hmid s hs)).1)).differentiableAt (by norm_num)).hasFDerivAt
      rw [hVl i _ (hin i _ (hmid s hs)).2, Vl, hFχ i _ (hmid s hs)]
      exact h2.comp_hasDerivAt s h1
    · simp [lin, hΦ0]
  let Y : Sys {x | x ∈ Ω ∧ g x = c} :=
    { φ := fun t x => ⟨Φ t x, hΩs x x.2.1 t, (hgs x x.2.1 t).trans x.2.2⟩
      cont := (hΦc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      zero := fun x => Subtype.ext (hΦ0 x)
      add := fun s t x => Subtype.ext (hΦa s t x)
      f := fun x => inner ℝ u (x : E3)
      fcont := continuous_const.inner continuous_subtype_val
      I := L.I
      fin := L.fin
      p := fun i => ⟨L.p i, L.pmem i⟩
      pinj := fun i j h => L.pinj (congrArg Subtype.val h)
      pfix := fun i t => Subtype.ext (hfix _ (hVp i) t)
      dec := by
        intro x hx
        have hne : ∀ t i, Φ t x ≠ L.p i := fun t i h => hx i (Subtype.ext (by
          have := hinv t x
          rw [h, hfix _ (hVp i)] at this
          exact this.symm))
        refine strictAnti_of_deriv_neg fun t => ?_
        have hd : HasDerivAt (fun t => inner ℝ u (Φ t x)) (inner ℝ u (V (Φ t x))) t :=
          (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hΦd x t)
        change deriv (fun t => inner ℝ u (Φ t x)) t < 0
        rw [hd.deriv]
        exact hVd _ (hΩs x x.2.1 t) ((hgs x x.2.1 t).trans x.2.2) (hne t)
      a := L.a
      b := L.b
      sgn := L.sgn
      χ := χ
      χemb := hemb
      χ0 := by
        intro i
        refine Subtype.ext ((hχ i 0 hb0).trans ?_)
        change (L.F i).symm (δ i * 0, δ i * 0, c) = L.p i
        rw [mul_zero, ← L.F0 i, (L.F i).left_inv (L.src i).1]
      χflow := by
        intro i z t hz hz'
        refine Subtype.ext ?_
        change Φ t (χ i z) = (χ i (lin (L.a i) (L.b i) t z) : E3)
        rw [hχ i z hz, hχ i _ hz', hflow i z t hz hz'] }
  refine ⟨Y, fun i => ⟨(hsm i).congr fun z hz => hχ i z hz, fun z hz => ?_⟩⟩
  have he : (fun z => (χ i z : E3)) =ᶠ[𝓝 z] χE i := by
    filter_upwards [hbo.mem_nhds hz] with w hw using hχ i w hw
  change Function.Injective (fderiv ℝ (fun z => (χ i z : E3)) z)
  rw [he.fderiv_eq]
  have hA := (((hsm i).contDiffAt (hbo.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hB := (((L.smooth i).contDiffAt ((L.F i).open_source.mem_nhds
    (hsrc i z hz))).differentiableAt (by norm_num)).hasFDerivAt
  have hM := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (δ i)).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul (δ i)).prodMk (hasFDerivAt_const c z))
  have hev : (L.F i ∘ χE i) =ᶠ[𝓝 z] fun z => (δ i * z.1, δ i * z.2, c) := by
    filter_upwards [hbo.mem_nhds hz] with w hw using hFχ i w hw
  have heq := (hB.comp z hA).unique (hM.congr_of_eventuallyEq hev)
  intro v w hvw
  have h1 := (DFunLike.congr_fun heq v).symm.trans
    ((congrArg (fderiv ℝ (L.F i) (χE i z)) hvw).trans (DFunLike.congr_fun heq w))
  have h2 : δ i * v.1 = δ i * w.1 := congrArg Prod.fst h1
  have h3 : δ i * v.2 = δ i * w.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1
  exact Prod.ext (mul_left_cancel₀ (hδ i).ne' h2) (mul_left_cancel₀ (hδ i).ne' h3)

end H6

namespace H6b
open MF

/-- A polynomial as a function on Euclidean space. -/
noncomputable def ev (Q : MvPolynomial (Fin 3) ℝ) (x : E3) : ℝ := MvPolynomial.eval x.ofLp Q

theorem ev_smooth (Q : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ 4 (ev Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : ev (MvPolynomial.C a) = fun _ => a := by
      funext x
      simp [ev]
    rw [this]
    exact contDiff_const
  | add p q hp hq =>
    have : ev (p + q) = fun x => ev p x + ev q x := by
      funext x
      simp [ev]
    rw [this]
    exact hp.add hq
  | mul_X p j hp =>
    have : ev (p * MvPolynomial.X j) = fun x => ev p x * (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x := by
      funext x
      simp [ev]
    rw [this]
    exact hp.mul (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff

theorem ev_diff (Q : MvPolynomial (Fin 3) ℝ) (x : E3) : HasFDerivAt (ev Q) (fderiv ℝ (ev Q) x) x :=
  ((ev_smooth Q).differentiable (by norm_num) x).hasFDerivAt

theorem ev_fderiv (Q : MvPolynomial (Fin 3) ℝ) (x : E3) (i : Fin 3) :
    fderiv ℝ (ev Q) x (EuclideanSpace.single i 1) = ev (MvPolynomial.pderiv i Q) x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : ev (MvPolynomial.C a) = fun _ => a := by
      funext x
      simp [ev]
    rw [this]
    simp [ev]
  | add p q hp hq =>
    have : ev (p + q) = ev p + ev q := by
      funext x
      simp [ev]
    rw [this, ((ev_diff p x).add (ev_diff q x)).fderiv]
    change fderiv ℝ (ev p) x _ + fderiv ℝ (ev q) x _ = _
    rw [hp, hq]
    simp [ev]
  | mul_X p j hp =>
    have : ev (p * MvPolynomial.X j) = ev p * ⇑(EuclideanSpace.proj j : E3 →L[ℝ] ℝ) := by
      funext x
      simp [ev]
    rw [this, ((ev_diff p x).mul (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt).fderiv]
    change ev p x * (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) (EuclideanSpace.single i 1) +
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x * fderiv ℝ (ev p) x (EuclideanSpace.single i 1) = _
    rw [hp]
    by_cases hij : i = j
    · subst hij
      simp [ev]
    · simp [ev, MvPolynomial.pderiv_X_of_ne (Ne.symm hij), Ne.symm hij]

/-- An open interval is cut out by two affine inequalities. -/
theorem interval (J : Set ℝ) (hJ : IsOpen J) (hc : IsPreconnected J) (hne : J.Nonempty) :
    ∃ α β γ δ : ℝ, ∀ s, s ∈ J ↔ 0 < α + β * s ∧ 0 < γ + δ * s := by
  have hlo : ∃ α β : ℝ, ∀ s, (s ∈ J → 0 < α + β * s) ∧ (0 < α + β * s → ∃ j ∈ J, j < s) := by
    by_cases hb : BddBelow J
    · refine ⟨-sInf J, 1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ s hs
        have h1 : s - ε / 2 ∈ J := hball (by
          rw [Real.ball_eq_Ioo]
          constructor <;> linarith)
        linarith [csInf_le hb h1]
      · exact exists_lt_of_csInf_lt hne (by linarith)
    · exact ⟨1, 0, fun s => ⟨fun _ => by norm_num, fun _ => not_bddBelow_iff.1 hb s⟩⟩
  have hhi : ∃ γ δ : ℝ, ∀ s, (s ∈ J → 0 < γ + δ * s) ∧ (0 < γ + δ * s → ∃ j ∈ J, s < j) := by
    by_cases hb : BddAbove J
    · refine ⟨sSup J, -1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ s hs
        have h1 : s + ε / 2 ∈ J := hball (by
          rw [Real.ball_eq_Ioo]
          constructor <;> linarith)
        linarith [le_csSup hb h1]
      · exact exists_lt_of_lt_csSup hne (by linarith)
    · exact ⟨1, 0, fun s => ⟨fun _ => by norm_num, fun _ => not_bddAbove_iff.1 hb s⟩⟩
  obtain ⟨α, β, h1⟩ := hlo
  obtain ⟨γ, δ, h2⟩ := hhi
  refine ⟨α, β, γ, δ, fun s => ⟨fun hs => ⟨(h1 s).1 hs, (h2 s).1 hs⟩, fun hs => ?_⟩⟩
  obtain ⟨j, hj, hjs⟩ := (h1 s).2 hs.1
  obtain ⟨k, hk, hsk⟩ := (h2 s).2 hs.2
  exact hc.ordConnected.out hj hk ⟨hjs.le, hsk.le⟩

theorem E1 (P : MvPolynomial (Fin 3) ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hc : ContractibleSpace (OMA.S_mo_477961.region P U)) :
    ∃ (Ω : Set MF.E3) (g : MF.E3 → ℝ) (c0 : ℝ), IsOpen Ω ∧
      Nonempty (OMA.S_mo_477961.region P U ≃ₜ Ω) ∧ ContDiffOn ℝ 4 g Ω ∧
      (∀ r, IsCompact (Ω ∩ g ⁻¹' Set.Iic r)) ∧ (∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) := by
  have hconn : IsConnected (OMA.S_mo_477961.region P U) :=
    isConnected_iff_connectedSpace.2 inferInstance
  have hPc : Continuous fun x : Fin 3 → ℝ => MvPolynomial.eval x P := MvPolynomial.continuous_eval P
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  have hx0U : MvPolynomial.eval x0 P ∈ U := hx0
  obtain ⟨α, β, γ, δ, hJ⟩ := interval (connectedComponentIn U (MvPolynomial.eval x0 P))
    hU.connectedComponentIn isPreconnected_connectedComponentIn
    ⟨_, mem_connectedComponentIn hx0U⟩
  have hreg : ∀ x, x ∈ OMA.S_mo_477961.region P U ↔
      0 < α + β * MvPolynomial.eval x P ∧ 0 < γ + δ * MvPolynomial.eval x P := by
    intro x
    rw [← hJ]
    constructor
    · intro hx
      refine (hconn.isPreconnected.image _ hPc.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hx0) ?_ (mem_image_of_mem _ hx)
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have h1 : MvPolynomial.eval x P ∈ U := connectedComponentIn_subset U _ hx
      exact h1
  let A : MvPolynomial (Fin 3) ℝ := MvPolynomial.C α + MvPolynomial.C β * P
  let B : MvPolynomial (Fin 3) ℝ := MvPolynomial.C γ + MvPolynomial.C δ * P
  let D : MvPolynomial (Fin 3) ℝ := A * B
  let N : MvPolynomial (Fin 3) ℝ := (∑ i, MvPolynomial.X i ^ 2) * (A * B) + B + A
  have hA : ∀ x : E3, ev A x = α + β * MvPolynomial.eval x.ofLp P := fun x => by simp [ev, A]
  have hB : ∀ x : E3, ev B x = γ + δ * MvPolynomial.eval x.ofLp P := fun x => by simp [ev, B]
  have hD : ∀ x : E3, ev D x = ev A x * ev B x := fun x => by simp only [ev, D, map_mul]
  have hN : ∀ x : E3, ev N x = ‖x‖ ^ 2 * (ev A x * ev B x) + ev B x + ev A x := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [ev, N, map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_X]
  have hAc := (ev_smooth A).continuous
  have hBc := (ev_smooth B).continuous
  have hDc := (ev_smooth D).continuous
  have hNc := (ev_smooth N).continuous
  let Ω : Set E3 := {x | 0 < ev A x ∧ 0 < ev B x}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const hAc).inter (isOpen_lt continuous_const hBc)
  have hDpos : ∀ x ∈ Ω, 0 < ev D x := fun x hx => by
    rw [hD]
    exact mul_pos hx.1 hx.2
  let g : E3 → ℝ := fun x => ev N x / ev D x
  have hgs : ContDiffOn ℝ 4 g Ω :=
    (ev_smooth N).contDiffOn.div (ev_smooth D).contDiffOn fun x hx => (hDpos x hx).ne'
  obtain ⟨M, hM⟩ := (H1.finite_critical_values N D).bddAbove
  refine ⟨Ω, g, M + 1, hΩ, ⟨?_⟩, hgs, fun r => ?_, fun x hx hcx h0 => ?_⟩
  · refine (Homeomorph.subtype (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph fun x => ?_).symm
    change (0 < ev A x ∧ 0 < ev B x) ↔ x.ofLp ∈ OMA.S_mo_477961.region P U
    rw [hreg, hA, hB]
  · have hset : Ω ∩ g ⁻¹' Iic r = {x | 1 ≤ r * ev A x} ∩ {x | 1 ≤ r * ev B x} ∩
        {x | 0 ≤ ev A x} ∩ {x | 0 ≤ ev B x} ∩ {x | ev N x ≤ r * ev D x} := by
      ext x
      constructor
      · rintro ⟨hx, hgx⟩
        have h1 : ev N x ≤ r * ev D x := (div_le_iff₀ (hDpos x hx)).1 hgx
        have h2 := h1
        rw [hN, hD] at h2
        have h3 : 0 ≤ ‖x‖ ^ 2 * (ev A x * ev B x) := by
          have := mul_pos hx.1 hx.2
          positivity
        refine ⟨⟨⟨⟨?_, ?_⟩, hx.1.le⟩, hx.2.le⟩, h1⟩
        · refine le_of_mul_le_mul_right (a := ev B x) ?_ hx.2
          linarith [hx.1]
        · refine le_of_mul_le_mul_right (a := ev A x) ?_ hx.1
          linarith [hx.2]
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        have h6 : 0 < ev A x := lt_of_le_of_ne h3 fun h => by
          simp only [mem_ofPred_eq] at h1
          rw [← h] at h1
          linarith
        have h7 : 0 < ev B x := lt_of_le_of_ne h4 fun h => by
          simp only [mem_ofPred_eq] at h2
          rw [← h] at h2
          linarith
        exact ⟨⟨h6, h7⟩, (div_le_iff₀ (hDpos x ⟨h6, h7⟩)).2 h5⟩
    have hclosed : IsClosed (Ω ∩ g ⁻¹' Iic r) := by
      rw [hset]
      exact ((((isClosed_le continuous_const (continuous_const.mul hAc)).inter
        (isClosed_le continuous_const (continuous_const.mul hBc))).inter
        (isClosed_le continuous_const hAc)).inter (isClosed_le continuous_const hBc)).inter
        (isClosed_le hNc (continuous_const.mul hDc))
    refine (isCompact_closedBall (0 : E3) (|r| + 1)).of_isClosed_subset hclosed ?_
    rintro x ⟨hx, hgx⟩
    have h1 : ev N x ≤ r * ev D x := (div_le_iff₀ (hDpos x hx)).1 hgx
    have h4 := hDpos x hx
    rw [hN, ← hD] at h1
    have h2 : ‖x‖ ^ 2 ≤ r := le_of_mul_le_mul_right (by linarith [hx.1, hx.2]) h4
    rw [mem_closedBall_zero_iff]
    by_contra h3
    nlinarith [not_le.1 h3, abs_nonneg r, le_abs_self r]
  · have hgd : HasFDerivAt g (0 : E3 →L[ℝ] ℝ) x := by
      rw [← h0]
      exact ((hgs.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hev : ev N =ᶠ[𝓝 x] fun y => g y * ev D y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact (div_mul_cancel₀ _ (hDpos y hy).ne').symm
    have hNd := (hgd.mul (ev_diff D x)).congr_of_eventuallyEq hev
    have hcrit : ∀ i, ev (MvPolynomial.pderiv i N) x = g x * ev (MvPolynomial.pderiv i D) x := by
      intro i
      rw [← ev_fderiv, ← ev_fderiv, hNd.fderiv]
      simp
    have hgN : ev N x = g x * ev D x := (div_mul_cancel₀ _ (hDpos x hx).ne').symm
    have := hM (show g x ∈ _ from ⟨x.ofLp, (hDpos x hx).ne', fun i => ?_, rfl⟩)
    · linarith
    · have he : ev (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D) x =
          ev (MvPolynomial.pderiv i N) x * ev D x - ev N x * ev (MvPolynomial.pderiv i D) x := by
        simp only [ev, map_sub, map_mul]
      change ev (MvPolynomial.pderiv i N * D - N * MvPolynomial.pderiv i D) x = 0
      rw [he, hcrit, hgN]
      ring

end H6b

namespace H7
open MeasureTheory
open scoped Convolution

abbrev V3 := Fin 3 → ℝ

noncomputable def dd (i : Fin 3) (f : V3 → ℝ) (x : V3) : ℝ := fderiv ℝ f x (Pi.single i 1)

noncomputable def JJ (F : Fin 3 → V3 → ℝ) (x : V3) : ℝ :=
  dd 0 (F 0) x * (dd 1 (F 1) x * dd 2 (F 2) x - dd 2 (F 1) x * dd 1 (F 2) x)
  + dd 1 (F 0) x * (dd 2 (F 1) x * dd 0 (F 2) x - dd 0 (F 1) x * dd 2 (F 2) x)
  + dd 2 (F 0) x * (dd 0 (F 1) x * dd 1 (F 2) x - dd 1 (F 1) x * dd 0 (F 2) x)

noncomputable def YY (F : Fin 3 → V3 → ℝ) (i : Fin 3) (x : V3) : ℝ :=
  F 0 x * (dd (i + 1) (F 1) x * dd (i + 2) (F 2) x - dd (i + 2) (F 1) x * dd (i + 1) (F 2) x)

theorem dd_cd {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) : ContDiff ℝ 1 (dd i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem dd_symm {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : V3) :
    dd i (dd j f) x = dd j (dd i f) x := by
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key : ∀ k l : Fin 3, dd k (dd l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    have h2 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ) : V3)).comp
          (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ) : V3)).hasFDerivAt.comp x
        (h1 x).hasFDerivAt
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single l 1)) x (Pi.single k 1) = _
    rw [h2.fderiv]
    rfl
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem dd_mul {f g : V3 → ℝ} {x : V3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : dd i (fun y => f y * g y) x = dd i f x * g x + f x * dd i g x := by
  unfold dd
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dd_sub {f g : V3 → ℝ} {x : V3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : dd i (fun y => f y - g y) x = dd i f x - dd i g x := by
  unfold dd
  rw [fderiv_fun_sub hf hg]
  rfl

theorem dd_congr {f g : V3 → ℝ} {x : V3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) : dd i f x = dd i g x := by
  unfold dd
  rw [h.fderiv_eq]

theorem div_YY {F : Fin 3 → V3 → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k)) (x : V3) :
    ∑ i, dd i (YY F i) x = JJ F x := by
  have d0 : ∀ k, DifferentiableAt ℝ (F k) x := fun k => (hF k).differentiable (by norm_num) x
  have d1 : ∀ k i, DifferentiableAt ℝ (dd i (F k)) x :=
    fun k i => (dd_cd (hF k) i).differentiable (by norm_num) x
  have key : ∀ i, dd i (YY F i) x =
      dd i (F 0) x * (dd (i + 1) (F 1) x * dd (i + 2) (F 2) x
        - dd (i + 2) (F 1) x * dd (i + 1) (F 2) x)
      + F 0 x * ((dd i (dd (i + 1) (F 1)) x * dd (i + 2) (F 2) x
          + dd (i + 1) (F 1) x * dd i (dd (i + 2) (F 2)) x)
        - (dd i (dd (i + 2) (F 1)) x * dd (i + 1) (F 2) x
          + dd (i + 2) (F 1) x * dd i (dd (i + 1) (F 2)) x)) := by
    intro i
    have e1 := dd_mul (d0 0) (((d1 1 (i + 1)).mul (d1 2 (i + 2))).sub
      ((d1 1 (i + 2)).mul (d1 2 (i + 1)))) i
    have e2 := dd_sub ((d1 1 (i + 1)).mul (d1 2 (i + 2))) ((d1 1 (i + 2)).mul (d1 2 (i + 1))) i
    have e3 := dd_mul (d1 1 (i + 1)) (d1 2 (i + 2)) i
    have e4 := dd_mul (d1 1 (i + 2)) (d1 2 (i + 1)) i
    refine e1.trans ?_
    rw [← e3, ← e4]
    congr 2
  rw [Fin.sum_univ_three, key, key, key]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [dd_symm (hF 1) 1 0, dd_symm (hF 1) 2 0, dd_symm (hF 1) 2 1,
    dd_symm (hF 2) 1 0, dd_symm (hF 2) 2 0, dd_symm (hF 2) 2 1]
  unfold JJ
  ring

theorem JJ_cont {F : Fin 3 → V3 → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k)) : Continuous (JJ F) := by
  have h : ∀ k i, Continuous (dd i (F k)) := fun k i => (dd_cd (hF k) i).continuous
  unfold JJ
  exact (((h _ _).mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)))).add
    ((h _ _).mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))))).add
    ((h _ _).mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))))

theorem flux {F : Fin 3 → V3 → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k)) {a b : V3} (hle : a ≤ b) :
    ∫ x in Icc a b, JJ F x = ∑ i : Fin 3,
      ((∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          YY F i (Fin.insertNth (α := fun _ => ℝ) i (b i) x)) -
        ∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          YY F i (Fin.insertNth (α := fun _ => ℝ) i (a i) x)) := by
  have hY : ∀ i, ContDiff ℝ 1 (YY F i) := fun i =>
    ((hF 0).of_le (by norm_num)).mul (((dd_cd (hF 1) _).mul (dd_cd (hF 2) _)).sub
      ((dd_cd (hF 1) _).mul (dd_cd (hF 2) _)))
  have e : (fun x => ∑ i, fderiv ℝ (YY F i) x (Pi.single i 1)) = JJ F :=
    funext fun x => div_YY hF x
  have := integral_divergence_of_hasFDerivAt_off_countable' a b hle (fun i => YY F i)
    (fun i x => fderiv ℝ (YY F i) x) ∅ countable_empty (fun i => (hY i).continuous.continuousOn)
    (fun x _ i => ((hY i).differentiable (by norm_num) x).hasFDerivAt)
    (by rw [e]; exact (JJ_cont hF).integrableOn_Icc)
  rw [← this, ← e]

theorem flux_congr {F F' : Fin 3 → V3 → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k))
    (hF' : ∀ k, ContDiff ℝ 2 (F' k)) {R0 : ℝ} (h : ∀ k x, R0 < ‖x‖ → F k x = F' k x)
    {a b : V3} (hle : a ≤ b) (ha : ∀ i, R0 < |a i|) (hb : ∀ i, R0 < |b i|) :
    ∫ x in Icc a b, JJ F x = ∫ x in Icc a b, JJ F' x := by
  rw [flux hF hle, flux hF' hle]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ x, R0 < ‖x‖ → YY F i x = YY F' i x := by
    intro x hx
    have hev : ∀ k, F k =ᶠ[𝓝 x] F' k := fun k => by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        using h k y hy
    unfold YY
    rw [h 0 x hx, dd_congr (hev 1), dd_congr (hev 1), dd_congr (hev 2), dd_congr (hev 2)]
  have n : ∀ (t : ℝ) (y : Fin 2 → ℝ), R0 < |t| →
      R0 < ‖(Fin.insertNth (α := fun _ => ℝ) i t y : V3)‖ := by
    intro t y ht
    have := norm_le_pi_norm (Fin.insertNth (α := fun _ => ℝ) i t y : V3) i
    rw [Fin.insertNth_apply_same] at this
    exact ht.trans_le this
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun y => key _ (n _ y (hb i)))
  · exact integral_congr_ae (Eventually.of_forall fun y => key _ (n _ y (ha i)))

theorem flux_per {F : Fin 3 → V3 → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k)) {a b : V3} (hle : a ≤ b)
    (h0 : b 0 = a 0 + 1) (h1 : b 1 = a 1 + 1)
    (p0 : ∀ k x, F k (x + Pi.single 0 1) = F k x) (p1 : ∀ k x, F k (x + Pi.single 1 1) = F k x)
    (lo : ∀ k x (s : ℝ), x 2 ≤ a 2 → F k (x + s • Pi.single 0 1) = F k x)
    (hi : ∀ k x (s : ℝ), b 2 ≤ x 2 → F k (x + s • Pi.single 1 1) = F k x) :
    ∫ x in Icc a b, JJ F x = 0 := by
  have per : ∀ j : Fin 3, (∀ k x, F k (x + Pi.single j 1) = F k x) → ∀ i x,
      YY F i (x + Pi.single j 1) = YY F i x := by
    intro j hj i x
    have hd : ∀ k l, dd l (F k) (x + Pi.single j 1) = dd l (F k) x := by
      intro k l
      unfold dd
      rw [← fderiv_comp_add_right, funext (hj k)]
    unfold YY
    rw [hj, hd, hd, hd, hd]
  have ins : ∀ (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ),
      (Fin.insertNth (α := fun _ => ℝ) i (t + 1) y : V3) =
        (Fin.insertNth (α := fun _ => ℝ) i t y : V3) + Pi.single i 1 := by
    intro i t y
    ext l
    refine Fin.succAboveCases i ?_ (fun l => ?_) l
    · simp
    · simp [Fin.succAbove_ne]
  have zero : ∀ (j k : Fin 3) (x : V3), (∀ s : ℝ, F k (x + s • Pi.single j 1) = F k x) →
      dd j (F k) x = 0 := by
    intro j k x hs
    unfold dd
    rw [← ((hF k).differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    unfold lineDeriv
    rw [funext hs]
    simp
  rw [flux hF hle, Fin.sum_univ_three, h0, h1]
  simp only [ins, per 0 p0, per 1 p1, sub_self, zero_add]
  have e1 : ∀ y : Fin 2 → ℝ, YY F 2 (Fin.insertNth (α := fun _ => ℝ) 2 (b 2) y) = 0 := by
    intro y
    have hx : b 2 ≤ (Fin.insertNth (α := fun _ => ℝ) 2 (b 2) y : V3) 2 := by
      rw [Fin.insertNth_apply_same]
    show F 0 _ * (dd 0 (F 1) _ * dd 1 (F 2) _ - dd 1 (F 1) _ * dd 0 (F 2) _) = 0
    rw [zero 1 2 _ fun s => hi 2 _ s hx, zero 1 1 _ fun s => hi 1 _ s hx]
    ring
  have e2 : ∀ y : Fin 2 → ℝ, YY F 2 (Fin.insertNth (α := fun _ => ℝ) 2 (a 2) y) = 0 := by
    intro y
    have hx : (Fin.insertNth (α := fun _ => ℝ) 2 (a 2) y : V3) 2 ≤ a 2 := by
      rw [Fin.insertNth_apply_same]
    show F 0 _ * (dd 0 (F 1) _ * dd 1 (F 2) _ - dd 1 (F 1) _ * dd 0 (F 2) _) = 0
    rw [zero 0 2 _ fun s => lo 2 _ s hx, zero 0 1 _ fun s => lo 1 _ s hx]
    ring
  simp only [e1, e2, integral_zero, sub_self]

theorem bump {r : ℝ} (hr : 0 < r) : ∃ ρ A : ℝ → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    (∀ x, r ≤ |x| → ρ x = 0) ∧ 0 < ρ 0 ∧ ContDiff ℝ 2 A ∧ ∀ x, HasDerivAt A (ρ x) x := by
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hA : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, φ t) (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (φ.continuous.intervalIntegrable _ _)
      (φ.continuous.stronglyMeasurableAtFilter _ _) φ.continuous.continuousAt
  refine ⟨φ, fun x => ∫ t in (0 : ℝ)..x, φ t, φ.continuous, fun x => φ.nonneg, fun x hx => ?_,
    ?_, ?_, hA⟩
  · exact φ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  · exact φ.pos_of_mem_ball (by simpa using hr)
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hA x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (hA x).deriv]
    exact φ.contDiff

/-- The components of a map followed by a function of one variable. -/
def co (A : ℝ → ℝ) (Ψ : V3 → V3) (k : Fin 3) (x : V3) : ℝ := A (Ψ x k)

theorem co_cd {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) {Ψ : V3 → V3} (hΨ : ContDiff ℝ 2 Ψ) (k : Fin 3) :
    ContDiff ℝ 2 (co A Ψ k) := hA.comp (contDiff_pi.1 hΨ k)

theorem JJ_co {ρ A : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (ρ x) x) {Ψ : V3 → V3} (hΨ : ContDiff ℝ 2 Ψ)
    (x : V3) : JJ (co A Ψ) x = JJ (co id Ψ) x * (ρ (Ψ x 0) * ρ (Ψ x 1) * ρ (Ψ x 2)) := by
  have key : ∀ i k, dd i (co A Ψ k) x = ρ (Ψ x k) * dd i (co id Ψ k) x := by
    intro i k
    have h1 : HasFDerivAt (co id Ψ k) (fderiv ℝ (co id Ψ k) x) x :=
      ((contDiff_pi.1 hΨ k).differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt (co A Ψ k) (ρ (Ψ x k) • fderiv ℝ (co id Ψ k) x) x :=
      (hA (Ψ x k)).comp_hasFDerivAt x h1
    unfold dd
    rw [h2.fderiv]
    rfl
  unfold JJ
  simp only [key]
  ring

theorem dd_lin {Ψ : V3 → V3} {L : V3 →L[ℝ] V3} {c x : V3} (h : Ψ =ᶠ[𝓝 x] fun y => L y + c)
    (i k : Fin 3) : dd i (co id Ψ k) x = L (Pi.single i 1) k := by
  have h1 : HasFDerivAt (fun y => (L y + c) k) ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) k).comp L) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp x
      (L.hasFDerivAt.add_const c)
  have h2 : co id Ψ k =ᶠ[𝓝 x] fun y => (L y + c) k := by
    filter_upwards [h] with y hy
    show Ψ y k = _
    rw [hy]
  rw [dd_congr h2]
  unfold dd
  rw [h1.fderiv]
  rfl

theorem om_zero {ρ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ x, r ≤ |x| → ρ x = 0) {y : V3}
    (hy : r ≤ ‖y‖) : ρ (y 0) * ρ (y 1) * ρ (y 2) = 0 := by
  by_contra hne
  refine absurd hy (not_le.2 ((pi_norm_lt_iff hr).2 fun i => ?_))
  by_contra hi
  have := h (y i) (not_lt.1 hi)
  fin_cases i <;> simp_all

theorem int_ne {ρ A : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (ρc : Continuous ρ) (ρ0 : ∀ x, 0 ≤ ρ x)
    (ρz : ∀ x, r ≤ |x| → ρ x = 0) (ρp : 0 < ρ 0) (hA : ∀ x, HasDerivAt A (ρ x) x)
    {Ψ : V3 → V3} (hΨ : ContDiff ℝ 2 Ψ) {a b x0 : V3} {D : ℝ} (hD : D ≠ 0)
    (h : ∀ x ∈ Icc a b, r ≤ ‖Ψ x‖ ∨ JJ (co id Ψ) x = D) (h0 : Ψ x0 = 0)
    (hx : ∀ i, a i < x0 i ∧ x0 i < b i) : ∫ x in Icc a b, JJ (co A Ψ) x ≠ 0 := by
  let om : V3 → ℝ := fun x => ρ (Ψ x 0) * ρ (Ψ x 1) * ρ (Ψ x 2)
  have hc : ∀ k, Continuous fun x => ρ (Ψ x k) := fun k =>
    ρc.comp ((continuous_apply k).comp hΨ.continuous)
  have omc : Continuous om := ((hc 0).mul (hc 1)).mul (hc 2)
  have e : ∫ x in Icc a b, JJ (co A Ψ) x = ∫ x in Icc a b, D * om x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hxI => ?_
    show JJ (co A Ψ) x = D * om x
    rw [JJ_co hA hΨ]
    rcases h x hxI with h | h
    · simp only [om, om_zero hr ρz h, mul_zero]
    · rw [h]
  rw [e, integral_const_mul]
  refine mul_ne_zero hD (ne_of_gt ?_)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (ρ0 _) (ρ0 _)) (ρ0 _)) omc.integrableOn_Icc]
  have ho : IsOpen (Function.support om ∩ Set.pi univ fun i => Ioo (a i) (b i)) :=
    omc.isOpen_support.inter (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
  refine (ho.measure_pos volume ⟨x0, ?_, fun i _ => hx i⟩).trans_le (measure_mono ?_)
  · show om x0 ≠ 0
    simp only [om, h0, Pi.zero_apply]
    positivity
  · rintro y ⟨h1, h2⟩
    exact ⟨h1, fun i => (h2 i trivial).1.le, fun i => (h2 i trivial).2.le⟩

theorem moll (G : V3 → V3) (hG : Continuous G) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : V3 → V3, ContDiff ℝ 2 G' ∧ (∀ x, ‖x‖ ≤ R → ‖G' x - G x‖ ≤ ε) ∧
      (∀ x e, (∀ y, ‖y - x‖ < 1 → G (y + e) = G y) → G' (x + e) = G' x) ∧
      (∀ x, (∀ y, ‖y - x‖ < 1 → G y = 0) → G' x = 0) := by
  have huc := (isCompact_closedBall (0 : V3) (R + 1)).uniformContinuousOn_of_continuous
    hG.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  let φ : ContDiffBump (0 : V3) := ⟨min δ 1 / 2, min δ 1, by positivity, by linarith⟩
  have ho : φ.rOut = min δ 1 := rfl
  let G' : V3 → V3 := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
  have eq : ∀ x, G' x = ∫ y, φ.normed volume y • G (x - y) := fun x => rfl
  have sup : ∀ y, 1 ≤ ‖y‖ → φ.normed volume y = 0 := by
    intro y hy
    rw [← Function.notMem_support, φ.support_normed_eq, mem_ball_zero_iff, ho, not_lt]
    exact (min_le_right _ _).trans hy
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hG.locallyIntegrable
  · intro x hx
    rw [← dist_eq_norm]
    refine ContDiffBump.dist_normed_convolution_le hG.aestronglyMeasurable fun y hy => ?_
    rw [mem_ball, ho] at hy
    have h1 := hy.trans_le (min_le_left _ _)
    have h2 := hy.trans_le (min_le_right _ _)
    refine h y ?_ x ?_ h1.le
    · rw [mem_closedBall_zero_iff]
      rw [dist_eq_norm] at h2
      have := norm_le_norm_add_norm_sub' y x
      linarith
    · rw [mem_closedBall_zero_iff]
      linarith
  · intro x e he
    rw [eq, eq]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show φ.normed volume y • G (x + e - y) = φ.normed volume y • G (x - y)
    rcases le_or_gt 1 ‖y‖ with hy | hy
    · rw [sup y hy, zero_smul, zero_smul]
    · rw [add_sub_right_comm, he (x - y) (by simpa using hy)]
  · intro x he
    rw [eq]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    show φ.normed volume y • G (x - y) = 0
    rcases le_or_gt 1 ‖y‖ with hy | hy
    · rw [sup y hy, zero_smul]
    · rw [he (x - y) (by simpa using hy), smul_zero]

end H7

namespace H7
open MeasureTheory MF

theorem crossing (Ψ : V3 → V3) (hΨ : Continuous Ψ)
    (p0 : ∀ x, Ψ (x + Pi.single 0 1) = Ψ x) (p1 : ∀ x, Ψ (x + Pi.single 1 1) = Ψ x)
    (lo : ∀ x (s : ℝ), x 2 ≤ -2 → Ψ (x + s • Pi.single 0 1) = Ψ x)
    (hi : ∀ x (s : ℝ), 2 ≤ x 2 → Ψ (x + s • Pi.single 1 1) = Ψ x)
    (z : ∀ x, |x 0| ≤ 1 / 2 → |x 1| ≤ 1 / 2 → Ψ x = 0 → x = 0)
    (L : V3 →L[ℝ] V3) (hL : HasFDerivAt Ψ L 0) (inj : ∀ x, L x = 0 → x = 0) (h0 : Ψ 0 = 0) :
    False := by
  obtain ⟨K, hK, hKL⟩ := (L : V3 →ₗ[ℝ] V3).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 inj)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : ∀ x, ‖x‖ ≤ K * ‖L x‖ := fun x => by
    have := hKL.le_mul_dist x 0
    simpa using this
  have hsmall := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL).def
    (show (0 : ℝ) < 1 / (2 * K) by positivity)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  simp only [zero_add, h0, sub_zero, dist_zero_right] at hδs
  obtain ⟨d, hd⟩ : ∃ d, d = min δ (1 / 4) := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ lt_min hδ (by norm_num)
  have d1 : d ≤ δ := hd ▸ min_le_left _ _
  have d2 : d ≤ 1 / 4 := hd ▸ min_le_right _ _
  let χ : ContDiffBump (0 : V3) := ⟨d / 2, d, by positivity, by linarith⟩
  have χ0 : ∀ x, d ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have χ1 : ∀ x, ‖x‖ ≤ d / 2 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)
  have χs : ∀ x, ‖1 - χ x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [χ.nonneg (x := x), χ.le_one (x := x)]
  let M : V3 → V3 := fun x => Ψ x + χ x • (L x - Ψ x)
  have Mc : Continuous M := hΨ.add (χ.continuous.smul (L.continuous.sub hΨ))
  let a : V3 := ![-(1 / 2), -(1 / 2), -3]
  let b : V3 := ![1 / 2, 1 / 2, 3]
  have hle : a ≤ b := by
    intro i
    fin_cases i <;> simp [a, b] <;> norm_num
  have hI : ∀ x ∈ Icc a b, |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2 ∧ |x 2| ≤ 3 := fun x hx =>
    ⟨abs_le.2 ⟨hx.1 0, hx.2 0⟩, abs_le.2 ⟨hx.1 1, hx.2 1⟩, abs_le.2 ⟨hx.1 2, hx.2 2⟩⟩
  have hI3 : ∀ x ∈ Icc a b, ‖x‖ ≤ 3 := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hI x hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact h1.trans (by norm_num)
    · exact h2.trans (by norm_num)
    · exact h3
  have Mz : ∀ x ∈ Icc a b, M x = 0 → x = 0 := by
    intro x hx hM
    rcases lt_or_ge ‖x‖ d with h | h
    · have e1 : L x = (1 - χ x) • (L x - Ψ x) := by
        calc L x = L x - M x := by rw [hM, sub_zero]
          _ = (1 - χ x) • (L x - Ψ x) := by
            simp only [M, sub_smul, one_smul]
            abel
      have e2 : ‖L x‖ ≤ ‖L x - Ψ x‖ := by
        calc ‖L x‖ = ‖1 - χ x‖ * ‖L x - Ψ x‖ := by rw [← norm_smul, ← e1]
          _ ≤ 1 * ‖L x - Ψ x‖ := by gcongr; exact χs x
          _ = _ := one_mul _
      have e3 := hδs (h.trans_le d1)
      rw [norm_sub_rev] at e3
      have e4 := hb x
      have e5 : 1 / (2 * (K : ℝ)) * ‖x‖ ≤ ‖L x‖ / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      have e6 : ‖L x‖ ≤ 0 := by linarith
      exact inj x (norm_le_zero_iff.1 e6)
    · have : M x = Ψ x := by simp only [M, χ0 x h, zero_smul, add_zero]
      exact z x (hI x hx).1 (hI x hx).2.1 (this ▸ hM)
  have hS : IsCompact (Icc a b ∩ {x | d / 2 ≤ ‖x‖}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_norm)
  have hbn : (3 : ℝ) ≤ ‖b‖ := by
    have := norm_le_pi_norm b 2
    simpa [b] using this
  obtain ⟨y, hy, hymin⟩ := hS.exists_isMinOn ⟨b, right_mem_Icc.2 hle, by
    show d / 2 ≤ ‖b‖
    linarith⟩ Mc.norm.continuousOn
  have hm : 0 < ‖M y‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h1 := Mz y hy.1 h
    have h2 : d / 2 ≤ ‖y‖ := hy.2
    rw [h1, norm_zero] at h2
    linarith
  obtain ⟨m, hmd⟩ : ∃ m, m = ‖M y‖ := ⟨_, rfl⟩
  rw [← hmd] at hm
  have hmin : ∀ x ∈ Icc a b, d / 2 ≤ ‖x‖ → m ≤ ‖M x‖ := fun x h1 h2 => hmd ▸ hymin ⟨h1, h2⟩
  obtain ⟨Φ, G1, G2, G3, -⟩ := moll Ψ hΨ 3 (half_pos hm)
  obtain ⟨ρ, A, ρc, ρ0, ρz, ρp, A2, hA⟩ := bump (half_pos hm)
  let P : V3 → V3 := fun x => Φ x + χ x • (L x - Φ x)
  have cP : ContDiff ℝ 2 P := G1.add (χ.contDiff.smul (L.contDiff.sub G1))
  have P0 : P 0 = 0 := by
    simp only [P, χ1 0 (by rw [norm_zero]; positivity), one_smul, map_zero, zero_sub, add_neg_cancel]
  have near : ∀ x y : V3, ‖y - x‖ < 1 → |y 2 - x 2| < 1 := fun x y h =>
    (norm_le_pi_norm (y - x) 2).trans_lt h
  have e1 : ∫ x in Icc a b, JJ (co A Φ) x = 0 := by
    refine flux_per (co_cd A2 G1) hle (by simp [a, b]; norm_num) (by simp [a, b]; norm_num)
      ?_ ?_ ?_ ?_
    · intro k x
      unfold co
      rw [G3 x _ fun y _ => p0 y]
    · intro k x
      unfold co
      rw [G3 x _ fun y _ => p1 y]
    · intro k x s hx
      have hx' : x 2 ≤ -3 := hx
      unfold co
      rw [G3 x _ fun y hy => lo y s (by linarith [(abs_lt.1 (near x y hy)).2])]
    · intro k x s hx
      have hx' : 3 ≤ x 2 := hx
      unfold co
      rw [G3 x _ fun y hy => hi y s (by linarith [(abs_lt.1 (near x y hy)).1])]
  have hD : JJ (co id L) 0 ≠ 0 := by
    intro hD
    have hdet : (LinearMap.toMatrix' (L : V3 →ₗ[ℝ] V3)).det = 0 := by
      rw [← hD, Matrix.det_fin_three]
      unfold JJ
      simp only [dd_lin (Ψ := L) (L := L) (c := 0) (x := 0)
        (Eventually.of_forall fun y => (add_zero _).symm), LinearMap.toMatrix'_apply,
        ContinuousLinearMap.coe_coe]
      ring
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    rw [LinearMap.toMatrix'_mulVec] at hv0
    exact hv (inj v hv0)
  have e2 : ∫ x in Icc a b, JJ (co A P) x ≠ 0 := by
    refine int_ne (half_pos hm) ρc ρ0 ρz ρp hA cP (x0 := 0) hD (fun x hx => ?_) P0 fun i => ?_
    · rcases le_or_gt (d / 2) ‖x‖ with h | h
      · left
        have h1 := hmin x hx h
        have h2 := G2 x (hI3 x hx)
        have h3 : M x = P x - (1 - χ x) • (Φ x - Ψ x) := by
          simp only [M, P, sub_smul, one_smul, smul_sub]
          abel
        have h4 : ‖(1 - χ x) • (Φ x - Ψ x)‖ ≤ ‖Φ x - Ψ x‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (χs x)
        have h5 : ‖M x‖ ≤ ‖P x‖ + ‖(1 - χ x) • (Φ x - Ψ x)‖ := h3 ▸ norm_sub_le _ _
        linarith
      · right
        have hev : P =ᶠ[𝓝 x] fun y => L y + 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
          simp only [P, χ1 y (le_of_lt hy), one_smul, add_zero]
          abel
        unfold JJ
        simp only [dd_lin hev, dd_lin (Ψ := L) (L := L) (c := 0) (x := 0)
          (Eventually.of_forall fun y => (add_zero _).symm)]
    · fin_cases i <;> simp [a, b]
  refine e2 ((flux_congr (co_cd A2 cP) (co_cd A2 G1) (R0 := d) ?_ hle ?_ ?_).trans e1)
  · intro k x hx
    show A (P x k) = A (Φ x k)
    simp only [P, χ0 x hx.le, zero_smul, add_zero]
  · intro i
    fin_cases i <;> simp [a] <;> norm_num <;> linarith
  · intro i
    fin_cases i <;> simp [b] <;> norm_num <;> linarith

end H7

namespace H7
open MeasureTheory MF

theorem brouwerV (F : V3 → V3) (hF : Continuous F) (R : ℝ) (hR : ∀ x, R ≤ ‖x‖ → F x = x)
    (p : V3) : ∃ x, F x = p := by
  by_contra hne
  push Not at hne
  obtain ⟨S, hS⟩ : ∃ S, S = max R (‖p‖ + 1) := ⟨_, rfl⟩
  have hS1 : R ≤ S := hS ▸ le_max_left _ _
  have hS2 : ‖p‖ + 1 ≤ S := hS ▸ le_max_right _ _
  have hp := norm_nonneg p
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : V3) (S + 2)).exists_isMinOn
    ⟨0, by simp; linarith⟩ ((hF.sub (continuous_const (y := p))).norm.continuousOn)
  have hm : 0 < ‖F z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne z))
  set m := ‖F z - p‖ with hmdef
  have hmin : ∀ x, ‖x‖ ≤ S + 2 → m ≤ ‖F x - p‖ := fun x hx => hz (by simpa using hx)
  obtain ⟨G, G1, G2, -, G4⟩ := moll (fun x => F x - x) (hF.sub continuous_id) (S + 2) (half_pos hm)
  obtain ⟨ρ, A, ρc, ρ0, ρz, ρp, A2, hA⟩ := bump (half_pos hm)
  let Ψ : V3 → V3 := fun x => x + G x - p
  let Φ : V3 → V3 := fun x => x - p
  have cΨ : ContDiff ℝ 2 Ψ := (contDiff_id.add G1).sub contDiff_const
  have cΦ : ContDiff ℝ 2 Φ := contDiff_id.sub contDiff_const
  let a : V3 := fun _ => -(S + 2)
  let b : V3 := fun _ => S + 2
  have hS3 : 0 < S + 2 := by linarith
  have hle : a ≤ b := fun _ => by simp only [a, b]; linarith
  have hI : ∀ x ∈ Icc a b, ‖x‖ ≤ S + 2 := fun x hx =>
    (pi_norm_le_iff_of_nonneg hS3.le).2 fun i => abs_le.2 ⟨hx.1 i, hx.2 i⟩
  have e1 : ∫ x in Icc a b, JJ (co A Ψ) x = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc, integral_zero]
    intro x hx
    show JJ (co A Ψ) x = 0
    have h1 := hmin x (hI x hx)
    have h2 := G2 x (hI x hx)
    have h3 : F x - p = Ψ x - (G x - (F x - x)) := by simp only [Ψ]; abel
    have h4 : ‖F x - p‖ ≤ ‖Ψ x‖ + ‖G x - (F x - x)‖ := h3 ▸ norm_sub_le _ _
    rw [JJ_co hA cΨ, om_zero (half_pos hm) ρz (by linarith), mul_zero]
  have e2 : ∫ x in Icc a b, JJ (co A Φ) x ≠ 0 := by
    refine int_ne (half_pos hm) ρc ρ0 ρz ρp hA cΦ (x0 := p) one_ne_zero (fun x _ => Or.inr ?_)
      (sub_self p) fun i => ?_
    · have := dd_lin (Ψ := Φ) (L := ContinuousLinearMap.id ℝ V3) (c := -p) (x := x)
        (Eventually.of_forall fun y => sub_eq_add_neg y p)
      unfold JJ
      simp only [this]
      simp
    · have := abs_le.1 (norm_le_pi_norm p i)
      simp only [a, b]
      constructor <;> linarith [this.1, this.2]
  refine e2 ((flux_congr (co_cd A2 cΦ) (co_cd A2 cΨ) (R0 := S + 1) ?_ hle ?_ ?_).trans e1)
  · intro k x hx
    have : G x = 0 := G4 x fun y hy => by
      have := norm_le_norm_add_norm_sub' x y
      rw [norm_sub_rev] at this
      rw [hR y (by linarith), sub_self]
    show A ((x - p) k) = A ((x + G x - p) k)
    rw [this, add_zero]
  · intro i
    simp only [a, abs_neg, abs_of_pos hS3]
    linarith
  · intro i
    simp only [b, abs_of_pos hS3]
    linarith

theorem brouwer (F : E3 → E3) (hF : Continuous F) (h : ∃ R, ∀ x, R ≤ ‖x‖ → F x = x) :
    Function.Surjective F := by
  obtain ⟨R, hR⟩ := h
  intro p
  let e : E3 ≃L[ℝ] V3 := EuclideanSpace.equiv (Fin 3) ℝ
  have hn : ∀ y : V3, ‖y‖ ≤ ‖e.symm y‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (e.symm y) i
  obtain ⟨x, hx⟩ := brouwerV (fun y => e (F (e.symm y)))
    (e.continuous.comp (hF.comp e.symm.continuous)) R
    (fun y hy => by simp only [hR _ (hy.trans (hn y)), e.apply_symm_apply]) (e p)
  exact ⟨e.symm x, e.injective hx⟩

end H7

namespace H7
open MeasureTheory MF

/-- Pushing a loop on a level off the level, on both sides. -/
theorem push {Ω : Set E3} (hΩ : IsOpen Ω) {g : E3 → ℝ} (hg : ContDiffOn ℝ 2 g Ω) {c : ℝ}
    (hc : ∀ x ∈ Ω, g x = c → fderiv ℝ g x ≠ 0) {C : ℝ → E3} (hC : Continuous C)
    (pC : ∀ t, C (t + 1) = C t) (mC : ∀ t, C t ∈ Ω ∧ g (C t) = c) :
    ∃ N : ℝ → E3, Continuous N ∧ (∀ u, N (u + 1) = N u) ∧ 0 < fderiv ℝ g (C 0) (N 0) ∧
      ∀ (u t : ℝ), |t| ≤ 1 → C u + t • N u ∈ Ω ∧ (0 < t → c < g (C u + t • N u)) ∧
        (t < 0 → g (C u + t • N u) < c) := by
  let W : ℝ → E3 := fun u => H2.w g (C u)
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := C) (g := H2.w g)
      (H2.contDiffAt_w (hg.contDiffAt (hΩ.mem_nhds (mC u).1)) (hc _ (mC u).1 (mC u).2)).continuousAt
      hC.continuousAt
  have hW1 : ∀ u, fderiv ℝ g (C u) (W u) = 1 := fun u => H2.fderiv_w (hc _ (mC u).1 (mC u).2)
  let q : ℝ × ℝ → E3 := fun z => C z.2 + z.1 • W z.2
  have hq : Continuous q := (hC.comp continuous_snd).add
    (continuous_fst.smul (hWc.comp continuous_snd))
  have q0 : ∀ u, q (0, u) = C u := fun u => by simp [q]
  have hfd : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      q (t, u) ∈ Ω ∧ 0 < fderiv ℝ g (q (t, u)) (W u) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t u => q (t, u) ∈ Ω ∧ 0 < fderiv ℝ g (q (t, u)) (W u)) fun u _ => ?_
    have h1 : q (0, u) ∈ Ω := q0 u ▸ (mC u).1
    have h2 : ∀ᶠ z in 𝓝 ((0 : ℝ), u), q z ∈ Ω := hq.continuousAt (hΩ.mem_nhds h1)
    have h3 : ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ g (q z) (W z.2)) (0, u) :=
      (ContinuousAt.comp (f := q) (g := fderiv ℝ g) (hfd.continuousAt (hΩ.mem_nhds h1))
        hq.continuousAt).clm_apply (hWc.comp continuous_snd).continuousAt
    have h4 : 0 < fderiv ℝ g (q (0, u)) (W u) := by rw [q0, hW1]; exact one_pos
    exact h2.and (h3.eventually (lt_mem_nhds h4))
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 ev
  have pC' : Function.Periodic C 1 := pC
  have fr : ∀ u, C (Int.fract u) = C u := fun u => by
    have := pC'.sub_int_mul_eq (x := u) ⌊u⌋
    rwa [mul_one] at this
  have hall : ∀ t, |t| ≤ ε / 2 → ∀ u, q (t, u) ∈ Ω ∧ 0 < fderiv ℝ g (q (t, u)) (W u) := by
    intro t ht u
    have := hev (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) (Int.fract u)
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    simpa only [q, W, fr] using this
  have mono : ∀ u, StrictMonoOn (fun t => g (q (t, u))) (Icc (-(ε / 2)) (ε / 2)) := by
    intro u
    have hd : ∀ t ∈ Icc (-(ε / 2)) (ε / 2),
        HasDerivAt (fun t => g (q (t, u))) (fderiv ℝ g (q (t, u)) (W u)) t := by
      intro t ht
      have h1 : HasFDerivAt g (fderiv ℝ g (q (t, u))) (q (t, u)) :=
        ((hg.contDiffAt (hΩ.mem_nhds (hall t (abs_le.2 ht) u).1)).differentiableAt
          (by norm_num)).hasFDerivAt
      have h2 : HasDerivAt (fun t => q (t, u)) (W u) t := by
        have := ((hasDerivAt_id t).smul_const (W u)).const_add (C u)
        rwa [one_smul] at this
      exact h1.comp_hasDerivAt t h2
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    rw [(hd t ht').deriv]
    exact (hall t (abs_le.2 ht') u).2
  have hz : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  refine ⟨fun u => (ε / 2) • W u, (by fun_prop), fun u => by simp only [W, pC], ?_, ?_⟩
  · show 0 < fderiv ℝ g (C 0) ((ε / 2) • W 0)
    rw [map_smul, hW1, smul_eq_mul]
    linarith
  · intro u t ht
    have ht2 : |t * (ε / 2)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos (half_pos hε)]
      exact mul_le_of_le_one_left (half_pos hε).le ht
    have e : C u + t • (ε / 2) • W u = q (t * (ε / 2), u) := by simp only [q, smul_smul]
    have e0 : g (q (0, u)) = c := by rw [q0, (mC u).2]
    show C u + t • (ε / 2) • W u ∈ Ω ∧ (0 < t → c < g (C u + t • (ε / 2) • W u)) ∧
      (t < 0 → g (C u + t • (ε / 2) • W u) < c)
    rw [e]
    refine ⟨(hall _ ht2 u).1, fun h => ?_, fun h => ?_⟩
    · have := mono u hz (abs_le.1 ht2) (mul_pos h (half_pos hε))
      simpa only [e0] using this
    · have := mono u (abs_le.1 ht2) hz (mul_neg_of_neg_of_pos h (half_pos hε))
      simpa only [e0] using this

/-- A contraction of a contractible space, with time in the whole line. -/
theorem contr (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    ∃ (H : ℝ × X → X) (q : X), Continuous H ∧ (∀ s x, s ≤ 0 → H (s, x) = x) ∧
      ∀ s x, 1 ≤ s → H (s, x) = q := by
  obtain ⟨q, ⟨h⟩⟩ := id_nullhomotopic X
  refine ⟨fun z => h (projIcc 0 1 zero_le_one z.1, z.2), q,
    h.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd),
    fun s x hs => ?_, fun s x hs => ?_⟩
  · simp only [projIcc_of_le_left _ hs]
    exact h.apply_zero x
  · simp only [projIcc_of_right_le _ hs]
    exact h.apply_one x

theorem int_zero {x : ℝ} (hx : |x| ≤ 1 / 2) (h : ∃ n : ℤ, x = n) : x = 0 := by
  obtain ⟨n, rfl⟩ := h
  have h1 : |(n : ℝ)| < 1 := hx.trans_lt (by norm_num)
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff.1 h2, Int.cast_zero]

/-- Two loops on a level that cross exactly once, transversally. The hypothesis `h0` that they meet
at parameter zero is needed. -/
theorem A1 (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) (C D : ℝ → E3) (hC : Continuous C) (hD : Continuous D)
    (pC : ∀ t, C (t + 1) = C t) (pD : ∀ t, D (t + 1) = D t) (mC : ∀ t, C t ∈ Ω ∧ g (C t) = c)
    (mD : ∀ t, D t ∈ Ω ∧ g (D t) = c)
    (hloc : ∃ ε > 0, ContDiffOn ℝ 1 C (Ioo (-ε) ε) ∧ ContDiffOn ℝ 1 D (Ioo (-ε) ε))
    (hind : LinearIndependent ℝ ![deriv C 0, deriv D 0])
    (hone : ∀ s t, C s = D t → (∃ n : ℤ, s = n) ∧ ∃ n : ℤ, t = n) (h0 : C 0 = D 0) : False := by
  have hg2 : ContDiffOn ℝ 2 g Ω := hg.of_le (by norm_num)
  obtain ⟨N, Nc, pN, N0, hN⟩ := push hΩ hg2 (fun x hx h => hc x hx (h ▸ hcc.le)) hC pC mC
  have hCN : ∀ t : ℝ, Continuous fun u => C u + t • N u := fun t => hC.add (Nc.const_smul t)
  have a1 : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have a2 : |(-1 : ℝ)| ≤ 1 := by rw [abs_neg, abs_one]
  -- a level above `c` and below the pushed loop
  obtain ⟨c1, hc1, hc1'⟩ : ∃ c1, c < c1 ∧ ∀ u, c1 ≤ g (C u + (1 : ℝ) • N u) := by
    have hcont : Continuous fun u => g (C u + (1 : ℝ) • N u) :=
      continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
        (f := fun u => C u + (1 : ℝ) • N u) (g := g)
        (hg2.contDiffAt (hΩ.mem_nhds (hN u 1 a1).1)).continuousAt (hCN 1).continuousAt
    obtain ⟨u0, -, hu0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ hcont.continuousOn
    refine ⟨_, (hN u0 1 a1).2.1 one_pos, fun u => ?_⟩
    have hper : Function.Periodic (fun u => g (C u + (1 : ℝ) • N u)) 1 := fun u => by
      simp only [pC, pN]
    have h1 := hper.sub_int_mul_eq (x := u) ⌊u⌋
    rw [mul_one] at h1
    have h2 := hu0 (show Int.fract u ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
    exact le_trans h2 (le_of_eq h1)
  obtain ⟨e1⟩ := H2.collar Ω hΩ g hg2 hproper c fun x hx h => hc x hx (hcc.le.trans h)
  obtain ⟨e2⟩ := H2.collar Ω hΩ g hg2 hproper c1 fun x hx h =>
    hc x hx (hcc.le.trans (hc1.le.trans h))
  have k1 : ContractibleSpace ↥(Ω ∩ g ⁻¹' Iio c) := e1.symm.contractibleSpace
  have k2 : ContractibleSpace ↥(Ω ∩ g ⁻¹' Iio c1) := e2.symm.contractibleSpace
  obtain ⟨H, q, Hc, H0, H1⟩ := contr ↥(Ω ∩ g ⁻¹' Iio c)
  obtain ⟨H', q', Hc', H0', H1'⟩ := contr ↥(Ω ∩ g ⁻¹' Iio c1)
  let lo : ℝ → ↥(Ω ∩ g ⁻¹' Iio c) := fun u =>
    ⟨C u + (-1 : ℝ) • N u, (hN u (-1) a2).1, (hN u (-1) a2).2.2 (by norm_num)⟩
  have loc : Continuous lo := (hCN (-1)).subtype_mk _
  have plo : ∀ u, lo (u + 1) = lo u := fun u => Subtype.ext (by simp only [lo, pC, pN])
  let up : ℝ → ↥(Ω ∩ g ⁻¹' Iio c1) := fun v => ⟨D v, (mD v).1, by
    show g (D v) < c1
    rw [(mD v).2]
    exact hc1⟩
  have upc : Continuous up := hD.subtype_mk _
  have pup : ∀ u, up (u + 1) = up u := fun u => Subtype.ext (pD u)
  let k : ℝ → ℝ := fun t => max (-1) (min t 1)
  have kc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  let Γ : ℝ → ℝ → E3 := fun u t =>
    if t ≤ -1 then (H (-1 - t, lo u) : E3) else C u + k t • N u
  let Δ : ℝ → ℝ → E3 := fun v t => (H' (t - 1, up v) : E3)
  have Γc : Continuous fun x : V3 => Γ (x 0) (x 2) := by
    refine Continuous.if_le ?_ ?_ (continuous_apply 2) continuous_const fun x hx => ?_
    · exact continuous_subtype_val.comp (Hc.comp ((continuous_const.sub (continuous_apply 2)).prodMk
        (loc.comp (continuous_apply 0))))
    · exact (hC.comp (continuous_apply 0)).add ((kc.comp (continuous_apply 2)).smul
        (Nc.comp (continuous_apply 0)))
    · rw [hx, H0 _ _ (by norm_num)]
      simp [lo, k]
  have Δc : Continuous fun x : V3 => Δ (x 1) (x 2) :=
    continuous_subtype_val.comp (Hc'.comp (((continuous_apply 2).sub continuous_const).prodMk
      (upc.comp (continuous_apply 1))))
  have Δ1 : ∀ v t, t ≤ 1 → Δ v t = D v := fun v t ht => by
    simp only [Δ, H0' _ _ (sub_nonpos.2 ht), up]
  have kt : ∀ t, |t| ≤ 1 → k t = t := fun t ht => by
    have := abs_le.1 ht
    simp only [k, min_eq_left this.2, max_eq_right this.1]
  let e : E3 ≃L[ℝ] V3 := EuclideanSpace.equiv (Fin 3) ℝ
  let L0 : V3 →L[ℝ] E3 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (deriv C 0)
      + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight (N 0))
      - (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (deriv D 0)
  have dC : HasDerivAt C (deriv C 0) 0 :=
    (differentiableAt_of_deriv_ne_zero (hind.ne_zero 0)).hasDerivAt
  have dD : HasDerivAt D (deriv D 0) 0 :=
    (differentiableAt_of_deriv_ne_zero (hind.ne_zero 1)).hasDerivAt
  have hL0 : HasFDerivAt (fun x : V3 => Γ (x 0) (x 2) - Δ (x 1) (x 2)) L0 0 := by
    have pr : ∀ i : Fin 3, HasFDerivAt (fun x : V3 => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) 0 := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
    have t1 : HasFDerivAt (fun x : V3 => C (x 0))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (deriv C 0)) 0 := by
      have h := HasFDerivAt.comp (g := C) (f := fun x : V3 => x 0) (0 : V3)
        (show HasFDerivAt C _ ((0 : V3) 0) from dC.hasFDerivAt) (pr 0)
      refine h.congr_fderiv ?_
      ext v
      simp
    have t2 : HasFDerivAt (fun x : V3 => D (x 1))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (deriv D 0)) 0 := by
      have h := HasFDerivAt.comp (g := D) (f := fun x : V3 => x 1) (0 : V3)
        (show HasFDerivAt D _ ((0 : V3) 1) from dD.hasFDerivAt) (pr 1)
      refine h.congr_fderiv ?_
      ext v
      simp
    have t3 : HasFDerivAt (fun x : V3 => x 2 • N (x 0))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight (N 0)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
      have hcN : ContinuousAt (fun x : V3 => N (x 0)) 0 :=
        (Nc.comp (continuous_apply 0)).continuousAt
      filter_upwards [Metric.continuousAt_iff'.1 hcN ε hε] with x hx
      have h1 : (0 + x : V3) 2 • N ((0 + x : V3) 0) - (0 : V3) 2 • N ((0 : V3) 0)
          - ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight (N 0)) x
          = x 2 • (N (x 0) - N 0) := by
        simp [smul_sub]
      rw [h1, norm_smul, mul_comm]
      rw [dist_eq_norm] at hx
      exact mul_le_mul hx.le (norm_le_pi_norm x 2) (norm_nonneg _) hε.le
    refine ((t1.add t3).sub t2).congr_of_eventuallyEq ?_
    have hop : ∀ᶠ x : V3 in 𝓝 0, ‖x‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    filter_upwards [hop] with x hx
    have h2 : |x 2| < 1 := (norm_le_pi_norm x 2).trans_lt hx
    have h3 := abs_lt.1 h2
    show Γ (x 0) (x 2) - Δ (x 1) (x 2) = C (x 0) + x 2 • N (x 0) - D (x 1)
    rw [Δ1 _ _ h3.2.le]
    simp only [Γ, if_neg (not_le.2 h3.1), kt _ h2.le]
  have gd : HasFDerivAt g (fderiv ℝ g (C 0)) (C 0) :=
    ((hg2.contDiffAt (hΩ.mem_nhds (mC 0).1)).differentiableAt (by norm_num)).hasFDerivAt
  have gC : fderiv ℝ g (C 0) (deriv C 0) = 0 := by
    have h1 := gd.comp_hasDerivAt 0 dC
    have h2 : g ∘ C = fun _ => c := funext fun t => (mC t).2
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 c)
  have gD : fderiv ℝ g (C 0) (deriv D 0) = 0 := by
    rw [h0] at gd ⊢
    have h1 := gd.comp_hasDerivAt 0 dD
    have h2 : g ∘ D = fun _ => c := funext fun t => (mD t).2
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 c)
  have inj : ∀ x, L0 x = 0 → x = 0 := by
    intro x hx
    have hx' : x 0 • deriv C 0 + x 2 • N 0 - x 1 • deriv D 0 = 0 := hx
    have h1 := congrArg (fderiv ℝ g (C 0)) hx'
    simp only [map_sub, map_add, map_smul, gC, gD, smul_eq_mul, mul_zero, zero_add, sub_zero,
      map_zero] at h1
    have x2 : x 2 = 0 := (mul_eq_zero.1 h1).resolve_right N0.ne'
    rw [x2, zero_smul, add_zero, sub_eq_add_neg, ← neg_smul] at hx'
    obtain ⟨x0, x1⟩ := LinearIndependent.pair_iff.1 hind _ _ hx'
    ext i
    fin_cases i
    · exact x0
    · exact neg_eq_zero.1 x1
    · exact x2
  have Γp : ∀ u t, Γ (u + 1) t = Γ u t := fun u t => by simp only [Γ, plo, pC, pN]
  have Δp : ∀ u t, Δ (u + 1) t = Δ u t := fun u t => by simp only [Δ, pup]
  refine crossing (fun x => e (Γ (x 0) (x 2) - Δ (x 1) (x 2))) (e.continuous.comp (Γc.sub Δc))
    ?_ ?_ ?_ ?_ ?_ ((e : E3 →L[ℝ] V3).comp L0) (e.hasFDerivAt.comp 0 hL0)
    (fun x hx => inj x (e.map_eq_zero_iff.1 hx)) ?_
  · intro x
    simp [Γp]
  · intro x
    simp [Δp]
  · intro x s hx
    have h2 : (x + s • (Pi.single 0 1 : V3)) 2 = x 2 := by simp
    have h1 : (x + s • (Pi.single 0 1 : V3)) 1 = x 1 := by simp
    simp only [h1, h2, Γ, if_pos (show x 2 ≤ -1 by linarith),
      H1 _ _ (show 1 ≤ -1 - x 2 by linarith)]
  · intro x s hx
    have h2 : (x + s • (Pi.single 1 1 : V3)) 2 = x 2 := by simp
    have h1 : (x + s • (Pi.single 1 1 : V3)) 0 = x 0 := by simp
    simp only [h1, h2, Δ, H1' _ _ (show 1 ≤ x 2 - 1 by linarith)]
  · intro x hx0 hx1 hx
    have hx' : Γ (x 0) (x 2) = Δ (x 1) (x 2) := sub_eq_zero.1 (e.map_eq_zero_iff.1 hx)
    rcases le_or_gt (x 2) (-1) with h | h
    · exfalso
      rw [Δ1 _ _ (by linarith)] at hx'
      simp only [Γ, if_pos h] at hx'
      have h1 : g (H (-1 - x 2, lo (x 0)) : E3) < c := (H (-1 - x 2, lo (x 0))).2.2
      rw [hx', (mD _).2] at h1
      exact lt_irrefl _ h1
    · simp only [Γ, if_neg (not_le.2 h)] at hx'
      rcases le_or_gt (x 2) 1 with h' | h'
      · have ha : |x 2| ≤ 1 := abs_le.2 ⟨h.le, h'⟩
        rw [Δ1 _ _ h', kt _ ha] at hx'
        have h1 := (hN (x 0) (x 2) ha).2
        rw [hx', (mD _).2] at h1
        have x2 : x 2 = 0 := le_antisymm (not_lt.1 fun h => lt_irrefl _ (h1.1 h))
          (not_lt.1 fun h => lt_irrefl _ (h1.2 h))
        rw [x2, zero_smul, add_zero] at hx'
        obtain ⟨n0, n1⟩ := hone _ _ hx'
        ext i
        fin_cases i
        · exact int_zero hx0 n0
        · exact int_zero hx1 n1
        · exact x2
      · exfalso
        have hk : k (x 2) = 1 := by
          simp only [k, min_eq_right h'.le]
          norm_num
        rw [hk] at hx'
        have h1 : g (Δ (x 1) (x 2)) < c1 := (H' (x 2 - 1, up (x 1))).2.2
        rw [← hx'] at h1
        exact absurd (hc1' (x 0)) (not_le.2 h1)
  · show e (Γ 0 0 - Δ 0 0) = 0
    rw [Δ1 _ _ zero_le_one]
    simp only [Γ, if_neg (show ¬ (0 : ℝ) ≤ -1 by norm_num), kt 0 (by simp), zero_smul, add_zero, h0,
      sub_self, map_zero]

end H7

namespace H8
open MF

def Disc {S : Type} [TopologicalSpace S] (U : Set S) : Prop := IsOpen U ∧ Nonempty ((ℝ × ℝ) ≃ₜ U)

lemma pull {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : ∃ s : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
    (∀ x, r + 1 ≤ ‖x‖ → s x = x) ∧ (∀ x, ‖x‖ ≤ r → ‖s x‖ < ε) ∧
    ∀ x, ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ s x = l • x := by
  obtain ⟨e, he0, he1, her⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e * r < ε := by
    refine ⟨min 1 (ε / (r + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : min 1 (ε / (r + 1)) * r ≤ ε / (r + 1) * r :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hr
    have h2 : ε / (r + 1) * r < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let ρ : ℝ → ℝ := fun t => min 1 (max e (e + (t - r)))
  have hρc : Continuous ρ := by fun_prop
  have hρ0 : ∀ t, 0 < ρ t := fun t => lt_min one_pos (lt_max_of_lt_left he0)
  have hρ1 : ∀ t, ρ t ≤ 1 := fun t => min_le_left _ _
  have hρm : Monotone ρ := fun a b hab =>
    min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hρr : ∀ t, t ≤ r → ρ t = e := fun t ht => by
    simp only [ρ]
    rw [max_eq_left (by linarith), min_eq_right he1]
  have hρR : ∀ t, r + 1 ≤ t → ρ t = 1 := fun t ht => by
    simp only [ρ]
    exact min_eq_left (le_max_of_le_right (by linarith))
  let s : ℝ × ℝ → ℝ × ℝ := fun x => ρ ‖x‖ • x
  have hsc : Continuous s := by
    exact (hρc.comp continuous_norm).smul continuous_id
  have hsn : ∀ x, ‖s x‖ = ρ ‖x‖ * ‖x‖ := fun x => by
    simp only [s]
    rw [norm_smul, Real.norm_of_nonneg (hρ0 _).le]
  have hmono : ∀ a b, 0 ≤ a → a < b → ρ a * a < ρ b * b := fun a b ha hab =>
    (mul_le_mul_of_nonneg_right (hρm hab.le) ha).trans_lt (mul_lt_mul_of_pos_left hab (hρ0 b))
  have hid : ∀ x, r + 1 ≤ ‖x‖ → s x = x := fun x hx => by
    simp only [s]
    rw [hρR _ hx, one_smul]
  have hinj : Function.Injective s := by
    intro x y hxy
    have h1 : ρ ‖x‖ * ‖x‖ = ρ ‖y‖ * ‖y‖ := by rw [← hsn, ← hsn, hxy]
    have h2 : ‖x‖ = ‖y‖ := by
      rcases lt_trichotomy ‖x‖ ‖y‖ with h | h | h
      · exact absurd h1 (hmono _ _ (norm_nonneg _) h).ne
      · exact h
      · exact absurd h1 (hmono _ _ (norm_nonneg _) h).ne'
    have h3 : ρ ‖x‖ • x = ρ ‖x‖ • y := by
      have : ρ ‖x‖ • x = ρ ‖y‖ • y := hxy
      rwa [← h2] at this
    exact smul_right_injective _ (hρ0 ‖x‖).ne' h3
  have hsur : Function.Surjective s := by
    intro y
    have hT : (0 : ℝ) ≤ max (r + 1) ‖y‖ := le_max_of_le_right (norm_nonneg _)
    have hiv := intermediate_value_Icc hT
      (f := fun t => ρ t * t) (hρc.mul continuous_id).continuousOn
    obtain ⟨t, ht, hty⟩ := hiv (show ‖y‖ ∈ Icc _ _ from by
      constructor
      · simp
      · show ‖y‖ ≤ ρ (max (r + 1) ‖y‖) * max (r + 1) ‖y‖
        rw [hρR _ (le_max_left _ _), one_mul]
        exact le_max_right _ _)
    have hty' : ρ t * t = ‖y‖ := hty
    have hn : ‖(ρ t)⁻¹ • y‖ = t := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 t).le, ← hty',
        inv_mul_cancel_left₀ (hρ0 t).ne']
    refine ⟨(ρ t)⁻¹ • y, ?_⟩
    simp only [s]
    rw [hn, smul_smul, mul_inv_cancel₀ (hρ0 t).ne', one_smul]
  have hprop : IsProperMap s := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hsc, ?_⟩
    refine tendsto_id.congr' ?_
    have : (closedBall (0 : ℝ × ℝ) (r + 1))ᶜ ∈ cocompact (ℝ × ℝ) :=
      (isCompact_closedBall _ _).compl_mem_cocompact
    filter_upwards [this] with x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact (hid x hx.le).symm
  have hh : IsHomeomorph s :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hsc, hprop.isClosedMap, hinj, hsur⟩
  refine ⟨hh.homeomorph s, hid, ?_, fun x => ⟨ρ ‖x‖, hρ0 _, hρ1 _, rfl⟩⟩
  intro x hx
  show ‖s x‖ < ε
  rw [hsn, hρr _ hx]
  exact (mul_le_mul_of_nonneg_left hx he0.le).trans_lt her

lemma push_strip {k : ℝ} (hk : 0 ≤ k) : ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∃ B : Set (ℝ × ℝ), IsCompact B ∧
    (∀ z, z ∉ B → θ z = z) ∧ (∀ z, z.1 < 0 → (θ z).1 < 0) ∧ ∀ z, ‖z‖ ≤ k → (θ z).1 < 0 := by
  obtain ⟨s, h1, h2, h3⟩ := pull (r := k + 1) (ε := 1) (by linarith) one_pos
  let c : ℝ × ℝ := (-1, 0)
  have hc : ‖c‖ = 1 := by simp [c, Prod.norm_def]
  refine ⟨(Homeomorph.subRight c).trans (s.trans (Homeomorph.addRight c)), closedBall c (k + 2),
    isCompact_closedBall _ _, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, not_le, dist_eq_norm] at hz
    show s (z - c) + c = z
    rw [h1 _ (by linarith), sub_add_cancel]
  · intro z hz
    show (s (z - c) + c).1 < 0
    obtain ⟨l, hl0, hl1, hl⟩ := h3 (z - c)
    rw [hl]
    simp only [c, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    nlinarith
  · intro z hz
    show (s (z - c) + c).1 < 0
    have h4 : ‖z - c‖ ≤ k + 1 := (norm_sub_le _ _).trans (by rw [hc]; linarith)
    have h5 : |(s (z - c)).1| < 1 := (norm_fst_le (s (z - c))).trans_lt (h2 _ h4)
    simp only [c, Prod.fst_add] at h5 ⊢
    linarith [(abs_lt.1 h5).2]

noncomputable def Lmap (d M : ℝ) (hd : 0 < d) (hM : d ≤ M) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (max (d * x.1) (M * x.1) - d, d * x.2)
  invFun y := (min ((y.1 + d) / d) ((y.1 + d) / M), y.2 / d)
  left_inv x := by
    have hM0 : 0 < M := hd.trans_le hM
    ext
    · simp only [sub_add_cancel]
      rcases le_total 0 x.1 with h | h
      · rw [max_eq_right (mul_le_mul_of_nonneg_right hM h), mul_div_cancel_left₀ _ hM0.ne']
        refine min_eq_right ?_
        rw [le_div_iff₀ hd]
        nlinarith
      · rw [max_eq_left (mul_le_mul_of_nonpos_right hM h), mul_div_cancel_left₀ _ hd.ne']
        refine min_eq_left ?_
        rw [le_div_iff₀ hM0]
        nlinarith
    · simp only []
      field_simp
  right_inv y := by
    have hM0 : 0 < M := hd.trans_le hM
    ext
    · simp only []
      rw [sub_eq_iff_eq_add]
      generalize y.1 + d = u
      rcases le_total 0 u with h | h
      · have h1 : u / M ≤ u / d := div_le_div_of_nonneg_left h hd hM
        rw [min_eq_right h1, mul_div_cancel₀ _ hM0.ne']
        refine max_eq_right ?_
        rw [← mul_div_assoc, div_le_iff₀ hM0]
        nlinarith
      · have h1 : u / d ≤ u / M := by
          rw [div_le_div_iff₀ hd hM0]
          nlinarith
        rw [min_eq_left h1, mul_div_cancel₀ _ hd.ne']
        refine max_eq_left ?_
        rw [← mul_div_assoc, div_le_iff₀ hd]
        nlinarith
    · simp only []
      field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma push_ray {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hr : ray ⊆ W) {k : ℝ} (hk : 0 ≤ k) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∃ B : Set (ℝ × ℝ), IsCompact B ∧ B ⊆ W ∧
    (∀ z, z ∉ B → θ z = z) ∧ ∀ z, θ z ∈ ray → z ∈ ray ∧ k < z.1 := by
  obtain ⟨M, hMk⟩ : ∃ M, M = k + 1 := ⟨_, rfl⟩
  have hcp : IsCompact (Icc (0 : ℝ) (2 * M) ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨δ, hδ, hsub⟩ := hcp.exists_thickening_subset_open hW
    ((prod_mono Icc_subset_Ici_self subset_rfl).trans hr)
  obtain ⟨d, hd, hd1, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4 * d ≤ δ :=
    ⟨min 1 (δ / 4), lt_min one_pos (by linarith), min_le_left _ _,
      by linarith [min_le_right 1 (δ / 4)]⟩
  have hM0 : 0 < M := by linarith
  have hdM : d ≤ M := by linarith
  let L := Lmap d M hd hdM
  have hL : ∀ x, L x = (max (d * x.1) (M * x.1) - d, d * x.2) := fun x => rfl
  obtain ⟨s, h1, h2, h3⟩ := pull (r := 1) (ε := d / M) zero_le_one (by positivity)
  refine ⟨L.symm.trans (s.trans L), L '' closedBall 0 2,
    (isCompact_closedBall _ _).image L.continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hw1 := abs_le.1 ((norm_fst_le w).trans hw)
    have hw2 := abs_le.1 ((norm_snd_le w).trans hw)
    refine hsub (mem_thickening_iff.2 ⟨(max 0 (L w).1, 0), ⟨⟨le_max_left _ _, ?_⟩, rfl⟩, ?_⟩)
    · rw [hL]
      refine max_le (by linarith) ?_
      have : max (d * w.1) (M * w.1) ≤ 2 * M := max_le (by nlinarith) (by nlinarith)
      simp only []
      linarith
    · have h4 : -(2 * d) ≤ max (d * w.1) (M * w.1) := le_max_of_le_left (by nlinarith)
      rw [Prod.dist_eq, hL]
      refine max_lt ?_ ?_
      · simp only [Real.dist_eq]
        rw [abs_lt]
        constructor
        · rcases max_cases 0 (max (d * w.1) (M * w.1) - d) with h | h <;> linarith
        · linarith [le_max_right 0 (max (d * w.1) (M * w.1) - d)]
      · simp only [Real.dist_eq, sub_zero]
        rw [abs_lt]
        constructor <;> nlinarith
  · intro z hz
    show L (s (L.symm z)) = z
    have h4 : L.symm z ∉ closedBall (0 : ℝ × ℝ) 2 := fun h =>
      hz ⟨_, h, L.apply_symm_apply z⟩
    rw [mem_closedBall_zero_iff, not_le] at h4
    rw [h1 _ (by linarith), L.apply_symm_apply]
  · intro z
    obtain ⟨w, rfl⟩ := L.surjective z
    show L (s (L.symm (L w))) ∈ ray → _
    rw [L.symm_apply_apply]
    obtain ⟨l, hl0, hl1, hl⟩ := h3 w
    have hsn := h2 w
    rw [hl] at hsn ⊢
    rw [hL, hL]
    rintro ⟨h4, h5⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mem_Ici, mem_singleton_iff] at h4 h5
    have hw2 : w.2 = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h hd.ne'
      · exact (mul_eq_zero.1 h).resolve_left hl0.ne'
    have hw1 : 0 < w.1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h6 : l * w.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le hcon
      have : max (d * (l * w.1)) (M * (l * w.1)) ≤ 0 :=
        max_le (mul_nonpos_of_nonneg_of_nonpos hd.le h6) (mul_nonpos_of_nonneg_of_nonpos hM0.le h6)
      linarith
    have h7 : 0 < l * w.1 := mul_pos hl0 hw1
    rw [max_eq_right (mul_le_mul_of_nonneg_right hdM h7.le)] at h4
    have hw : 1 < w.1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h8 : ‖w‖ ≤ 1 := by
        rw [Prod.norm_def, hw2, norm_zero, Real.norm_of_nonneg hw1.le]
        exact max_le hcon zero_le_one
      have h9 := (abs_lt.1 ((norm_fst_le (l • w)).trans_lt (hsn h8))).2
      rw [Prod.smul_fst, smul_eq_mul, lt_div_iff₀ hM0] at h9
      linarith
    have h10 : M * w.1 ≤ max (d * w.1) (M * w.1) := le_max_right _ _
    have h11 : M < M * w.1 := by nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 ≤ max (d * w.1) (M * w.1) - d
      linarith
    · show d * w.2 = 0
      rw [hw2, mul_zero]
    · show k < max (d * w.1) (M * w.1) - d
      linarith

lemma extendHomeo' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {j : X → Y} (hj : IsOpenEmbedding j) (σ : X ≃ₜ X) {C : Set X} (hC : IsCompact C)
    (hσ : ∀ x, x ∉ C → σ x = x) :
    ∃ Θ : Y ≃ₜ Y, (∀ x, Θ (j x) = j (σ x)) ∧ ∀ y, y ∉ range j → Θ y = y := by
  have key : ∀ τ : X ≃ₜ X, (∀ x, x ∉ C → τ x = x) →
      Continuous (Function.extend j (j ∘ τ) id) := by
    intro τ hτ
    have ha : ∀ x, Function.extend j (j ∘ τ) id (j x) = j (τ x) := fun x =>
      hj.injective.extend_apply _ _ x
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      rw [← hj.continuousAt_iff]
      have : Function.extend j (j ∘ τ) id ∘ j = j ∘ τ := funext ha
      rw [this]
      exact (hj.continuous.comp τ.continuous).continuousAt
    · have hop : IsOpen (j '' C)ᶜ := (hC.image hj.continuous).isClosed.isOpen_compl
      have hyC : y ∈ (j '' C)ᶜ := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
      refine continuousAt_id.congr ?_
      filter_upwards [hop.mem_nhds hyC] with z hz
      by_cases hzr : ∃ x, j x = z
      · obtain ⟨x, rfl⟩ := hzr
        rw [ha, hτ x (fun h => hz ⟨x, h, rfl⟩), id]
      · rw [Function.extend_apply' _ _ _ hzr]
  have hσ' : ∀ x, x ∉ C → σ.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hσ x hx]
  have inv : ∀ τ τ' : X ≃ₜ X, (∀ x, τ' (τ x) = x) → ∀ y,
      Function.extend j (j ∘ τ') id (Function.extend j (j ∘ τ) id y) = y := by
    intro τ τ' h y
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [hj.injective.extend_apply, Function.comp_apply, hj.injective.extend_apply,
        Function.comp_apply, h]
    · rw [Function.extend_apply' _ _ _ hy, id, Function.extend_apply' _ _ _ hy, id]
  exact ⟨⟨⟨Function.extend j (j ∘ σ) id, Function.extend j (j ∘ σ.symm) id,
    inv σ σ.symm σ.symm_apply_apply, inv σ.symm σ σ.apply_symm_apply⟩, key σ hσ, key _ hσ'⟩,
    fun x => hj.injective.extend_apply _ _ x, fun y hy => Function.extend_apply' _ _ _ hy⟩

lemma Disc.cell {S : Type} [TopologicalSpace S] {U : Set S} (h : Disc U) :
    ∃ u : ℝ × ℝ → S, IsOpenEmbedding u ∧ range u = U := by
  obtain ⟨hU, ⟨e⟩⟩ := h
  refine ⟨fun z => (e z : S), hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  have : (fun z => (e z : S)) = Subtype.val ∘ e := rfl
  rw [this, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

lemma disc_of_cells {S : Type} [TopologicalSpace S] [T2Space S] {X : Set S} (hX : IsOpen X)
    (K : ℕ → Set S) (hK : ∀ n, IsCompact (K n)) (hKX : ∀ n, K n ⊆ X) (hcov : ∀ x ∈ X, ∃ n, x ∈ K n)
    (H : ∀ C : Set S, IsCompact C → C ⊆ X →
      ∃ u : ℝ × ℝ → S, IsOpenEmbedding u ∧ range u ⊆ X ∧ C ⊆ range u) : Disc X := by
  refine ⟨hX, H3.homeo_of_cells (M := X) (fun n => Subtype.val ⁻¹' K n) (fun n => ?_)
    (fun x => hcov x x.2) ?_⟩
  · exact IsInducing.subtypeVal.isCompact_preimage' (hK n)
      (by rw [Subtype.range_coe]; exact hKX n)
  · intro C hC
    obtain ⟨u, hu, huX, hCu⟩ := H (Subtype.val '' C) (hC.image continuous_subtype_val)
      (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    refine ⟨fun z => ⟨u z, huX ⟨z, rfl⟩⟩, ?_, ?_⟩
    · exact IsOpenEmbedding.of_comp _ hX.isOpenEmbedding_subtypeVal hu
    · intro x hx
      obtain ⟨z, hz⟩ := hCu ⟨x, hx, rfl⟩
      exact ⟨z, Subtype.ext hz⟩

lemma ball_exh (z : ℝ × ℝ) : ∃ n : ℕ, z ∈ closedBall (0 : ℝ × ℝ) n := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact ⟨n, mem_closedBall_zero_iff.2 hn⟩

lemma bdd_of_compact {A : Set (ℝ × ℝ)} (hA : IsCompact A) : ∃ k : ℝ, 0 ≤ k ∧ ∀ z ∈ A, ‖z‖ ≤ k := by
  obtain ⟨k, hk⟩ := hA.isBounded.exists_norm_le
  exact ⟨max k 0, le_max_right _ _, fun z hz => (hk z hz).trans (le_max_left _ _)⟩

theorem disc_strip {S : Type} [TopologicalSpace S] [T2Space S] (Y : Set S) (hY : Disc Y) (ν : ℝ × ℝ → S)
    (hν : IsOpenEmbedding ν) (h : ν ⁻¹' Y = {z | z.1 < 0}) : Disc (Y ∪ range ν) := by
  obtain ⟨u, hu, huY⟩ := hY.cell
  refine disc_of_cells (hY.1.union hν.isOpen_range)
    (fun n => u '' closedBall 0 n ∪ ν '' closedBall 0 n)
    (fun n => ((isCompact_closedBall _ _).image hu.continuous).union
      ((isCompact_closedBall _ _).image hν.continuous))
    (fun n => union_subset_union (huY ▸ image_subset_range _ _) (image_subset_range _ _)) ?_ ?_
  · rintro x (hx | ⟨z, rfl⟩)
    · rw [← huY] at hx
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨n, hn⟩ := ball_exh z
      exact ⟨n, Or.inl ⟨z, hn, rfl⟩⟩
    · obtain ⟨n, hn⟩ := ball_exh z
      exact ⟨n, Or.inr ⟨z, hn, rfl⟩⟩
  · intro C hC hCX
    have h1 : IsCompact (ν ⁻¹' (C ∩ Yᶜ)) := hν.isInducing.isCompact_preimage'
      (hC.inter_right hY.1.isClosed_compl) (fun x hx => (hCX hx.1).resolve_left hx.2)
    obtain ⟨k, hk, hkb⟩ := bdd_of_compact h1
    obtain ⟨θ, B, hB, hθ1, hθ2, hθ3⟩ := push_strip hk
    obtain ⟨Θ, hΘ1, hΘ2⟩ := extendHomeo' hν θ hB hθ1
    have hmem : ∀ z, ν z ∈ Y ↔ z.1 < 0 := fun z => by
      have : z ∈ ν ⁻¹' Y ↔ z ∈ {z : ℝ × ℝ | z.1 < 0} := by rw [h]
      exact this
    have hr : range (Θ.symm ∘ u) = Θ ⁻¹' Y := by
      rw [range_comp, huY, Θ.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    refine ⟨Θ.symm ∘ u, Θ.symm.isOpenEmbedding.comp hu, ?_, ?_⟩
    · rw [hr]
      intro x hx
      by_cases hxr : x ∈ range ν
      · exact Or.inr hxr
      · rw [mem_preimage, hΘ2 x hxr] at hx
        exact Or.inl hx
    · rw [hr]
      intro x hx
      by_cases hxr : x ∈ range ν
      · obtain ⟨z, rfl⟩ := hxr
        rw [mem_preimage, hΘ1, hmem]
        by_cases hz : z.1 < 0
        · exact hθ2 z hz
        · exact hθ3 z (hkb z ⟨hx, fun h' => hz ((hmem z).1 h')⟩)
      · rw [mem_preimage, hΘ2 x hxr]
        exact (hCX hx).resolve_right hxr

theorem disc_ray {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] (X : Set S) (hX : IsOpen X)
    (μ : ℝ × ℝ → S) (hμ : IsOpenEmbedding μ) (hsub : μ '' ray ⊆ X) (hcl : closure (μ '' ray) ∩ X ⊆ μ '' ray)
    (h : Disc (X \ μ '' ray)) : Disc X := by
  obtain ⟨u, hu, huY⟩ := h.cell
  have hrc : IsClosed ray := isClosed_Ici.prod isClosed_singleton
  refine disc_of_cells hX (fun n => u '' closedBall 0 n ∪ μ '' (closedBall 0 n ∩ ray))
    (fun n => ((isCompact_closedBall _ _).image hu.continuous).union
      (((isCompact_closedBall _ _).inter_right hrc).image hμ.continuous))
    (fun n => union_subset ((image_subset_range _ _).trans (huY ▸ sdiff_subset))
      ((image_mono inter_subset_right).trans hsub)) ?_ ?_
  · intro x hx
    by_cases hxr : x ∈ μ '' ray
    · obtain ⟨z, hz, rfl⟩ := hxr
      obtain ⟨n, hn⟩ := ball_exh z
      exact ⟨n, Or.inr ⟨z, ⟨hn, hz⟩, rfl⟩⟩
    · have hx' : x ∈ X \ μ '' ray := ⟨hx, hxr⟩
      rw [← huY] at hx'
      obtain ⟨z, rfl⟩ := hx'
      obtain ⟨n, hn⟩ := ball_exh z
      exact ⟨n, Or.inl ⟨z, hn, rfl⟩⟩
  · intro C hC hCX
    have h1 : IsCompact (μ ⁻¹' (C ∩ closure (μ '' ray))) := hμ.isInducing.isCompact_preimage'
      (hC.inter_right isClosed_closure)
      (fun x hx => image_subset_range _ _ (hcl ⟨hx.2, hCX hx.1⟩))
    obtain ⟨k, hk, hkb⟩ := bdd_of_compact h1
    obtain ⟨θ, B, hB, hBW, hθ1, hθ2⟩ := push_ray (hX.preimage hμ.continuous)
      (fun z hz => hsub ⟨z, hz, rfl⟩) hk
    obtain ⟨Θ, hΘ1, hΘ2⟩ := extendHomeo' hμ θ hB hθ1
    have hXX : ∀ x, Θ x ∈ X ↔ x ∈ X := by
      intro x
      by_cases hxr : x ∈ range μ
      · obtain ⟨z, rfl⟩ := hxr
        rw [hΘ1]
        by_cases hz : z ∈ B
        · have : θ z ∈ B := by
            by_contra hcon
            have := θ.injective (hθ1 _ hcon)
            rw [this] at hcon
            exact hcon hz
          exact ⟨fun _ => hBW hz, fun _ => hBW this⟩
        · rw [hθ1 z hz]
      · rw [hΘ2 x hxr]
    have hr : range (Θ.symm ∘ u) = Θ ⁻¹' (X \ μ '' ray) := by
      rw [range_comp, huY, Θ.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    refine ⟨Θ.symm ∘ u, Θ.symm.isOpenEmbedding.comp hu, ?_, ?_⟩
    · rw [hr]
      exact fun x hx => (hXX x).1 hx.1
    · rw [hr]
      intro x hx
      refine ⟨(hXX x).2 (hCX hx), ?_⟩
      rintro ⟨z', hz', hzx⟩
      by_cases hxr : x ∈ range μ
      · obtain ⟨z, rfl⟩ := hxr
        rw [hΘ1] at hzx
        rw [hμ.injective hzx] at hz'
        obtain ⟨h2, h3⟩ := hθ2 z hz'
        have h4 := hkb z ⟨hx, subset_closure ⟨z, h2, rfl⟩⟩
        have h5 := (le_abs_self _).trans ((norm_fst_le z).trans h4)
        linarith
      · rw [hΘ2 x hxr] at hzx
        exact hxr ⟨z', hzx⟩

lemma preconn_compl {r : ℝ} (hr : 0 ≤ r) : IsPreconnected (closedBall (0 : ℝ × ℝ) r)ᶜ := by
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have h1 : (closedBall (0 : ℝ × ℝ) r)ᶜ =
      (fun p : (ℝ × ℝ) × ℝ => p.2 • p.1) '' (sphere (0 : ℝ × ℝ) 1 ×ˢ Ioi r) := by
    ext x
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · intro hx
      have hx0 : 0 < ‖x‖ := hr.trans_lt hx
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      · show ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      simp only [mem_sphere_zero_iff_norm, mem_Ioi] at hy ht
      show r < ‖t • y‖
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (hr.trans ht.le)]
      exact ht
  rw [h1]
  exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioi).image _
    (by fun_prop)

theorem finite_end {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] (F : Set S)
    (hF : F.Finite) (h : Disc Fᶜ) : ∃ v, F = {v} := by
  obtain ⟨u, hu, huF⟩ := h.cell
  have hne : F.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [compl_empty] at huF
    have e : (ℝ × ℝ) ≃ₜ S := hu.toHomeomorphOfSurjective (range_eq_univ.1 huF)
    have : CompactSpace (ℝ × ℝ) := e.symm.compactSpace
    exact noncompact_univ (ℝ × ℝ) isCompact_univ
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, ?_⟩
  by_contra hcon
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ F, w ≠ v := by
    by_contra h'
    push Not at h'
    exact hcon (Subset.antisymm (fun x hx => h' x hx) (singleton_subset_iff.2 hv))
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  let A : Set S := U v
  let B : Set S := ⋃ x ∈ F \ {v}, U x
  have hA : IsOpen A := (hU v).2
  have hB : IsOpen B := isOpen_biUnion fun x _ => (hU x).2
  have hwB : w ∈ B := mem_biUnion (show w ∈ F \ {v} from ⟨hw, hwv⟩) (hU w).1
  have hAB : Disjoint A B := by
    rw [disjoint_iUnion₂_right]
    exact fun x hx => hUd hv hx.1 (fun h' => hx.2 h'.symm)
  have hFAB : F ⊆ A ∪ B := by
    intro x hx
    by_cases hxv : x = v
    · exact Or.inl (hxv ▸ (hU v).1)
    · exact Or.inr (mem_biUnion (show x ∈ F \ {v} from ⟨hx, hxv⟩) (hU x).1)
  have hcp : IsCompact (u ⁻¹' (A ∪ B)ᶜ) := hu.isInducing.isCompact_preimage'
    (hA.union hB).isClosed_compl.isCompact (by rw [huF]; exact compl_subset_compl.2 hFAB)
  obtain ⟨k, hk, hkb⟩ := bdd_of_compact hcp
  have hQ : IsClosed (u '' closedBall 0 k) :=
    ((isCompact_closedBall _ _).image hu.continuous).isClosed
  have huF' : ∀ z, u z ∉ F := fun z => by
    have : u z ∈ Fᶜ := huF ▸ mem_range_self z
    exact this
  have key : ∀ O : Set S, IsOpen O → (∃ x ∈ F, x ∈ O) → (∃ x ∈ F, x ∉ O) →
      (u '' (closedBall 0 k)ᶜ ∩ O).Nonempty := by
    rintro O hO ⟨x, hxF, hxO⟩ ⟨y, hyF, hyO⟩
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have h1 : O \ u '' closedBall 0 k = O ∩ F := by
      ext p
      constructor
      · rintro ⟨hp, hpk⟩
        refine ⟨hp, ?_⟩
        by_contra hpF
        have hp' : p ∈ Fᶜ := hpF
        rw [← huF] at hp'
        obtain ⟨z, rfl⟩ := hp'
        have : u z ∈ u '' (closedBall 0 k)ᶜ ∩ O := ⟨⟨z, fun hz => hpk ⟨z, hz, rfl⟩, rfl⟩, hp⟩
        rw [hem] at this
        exact this
      · rintro ⟨hp, hpF⟩
        refine ⟨hp, ?_⟩
        rintro ⟨z, _, rfl⟩
        exact huF' z hpF
    have h2 : IsClopen (O ∩ F) :=
      ⟨(hF.subset inter_subset_right).isClosed, h1 ▸ hO.sdiff hQ⟩
    rcases isClopen_iff.1 h2 with h3 | h3
    · exact (h3 ▸ (⟨hxO, hxF⟩ : x ∈ O ∩ F) : x ∈ (∅ : Set S))
    · exact hyO (h3 ▸ mem_univ y : y ∈ O ∩ F).1
  have hvB : v ∉ B := fun h' => disjoint_left.1 hAB (hU v).1 h'
  have hwA : w ∉ A := fun h' => disjoint_left.1 hAB h' hwB
  have hPc : IsPreconnected (u '' (closedBall 0 k)ᶜ) :=
    (preconn_compl hk).image _ hu.continuous.continuousOn
  obtain ⟨x, -, hxA, hxB⟩ := hPc A B hA hB (by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hcon'
    exact hz (mem_closedBall_zero_iff.2 (hkb z hcon')))
    (key A hA ⟨v, hv, (hU v).1⟩ ⟨w, hw, hwA⟩) (key B hB ⟨w, hw, hwB⟩ ⟨v, hv, hvB⟩)
  exact disjoint_left.1 hAB hxA hxB

theorem sphere_end {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] (v : S) (h : Disc ({v}ᶜ : Set S)) :
    Nonempty (S ≃ₜ sphere (0 : E3) 1) := by
  obtain ⟨u, hu, huF⟩ := h.cell
  have hr : Module.finrank ℝ (ℝ × ℝ) + 1 = Fintype.card (Fin 3) := by
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin]
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq v u hu.isEmbedding huF).symm.trans
    (onePointEquivSphereOfFinrankEq hr)⟩

end H8

namespace H9
open MF
open H8

section grow
variable {S : Type} [TopologicalSpace S]

def G (K : Cells S) (A : Set K.M) (Q : Set K.O) : Set S :=
  {x | (∃ m ∈ A, x ∈ K.T m) ∨ ∃ e ∈ Q, ∃ t, K.ν e (0, t) = x}

lemma T_open (K : Cells S) (m : K.M) : IsOpen (K.T m) := by
  obtain ⟨μ, h, h'⟩ := K.Tchart m
  rw [← h']; exact h.isOpen_range

lemma T_ne (K : Cells S) (m : K.M) : (K.T m).Nonempty := by
  obtain ⟨μ, h, h'⟩ := K.Tchart m
  rw [← h']; exact range_nonempty _

lemma G_open (K : Cells S) (A : Set K.M) (Q : Set K.O) (h : ∀ e ∈ Q, K.mp e ∈ A ∧ K.mn e ∈ A) :
    IsOpen (G K A Q) := by
  have : G K A Q = (⋃ m ∈ A, K.T m) ∪ ⋃ e ∈ Q, range (K.ν e) := by
    ext x
    simp only [G, mem_setOf_eq, mem_union, mem_iUnion, mem_range, exists_prop]
    constructor
    · rintro (h | ⟨e, he, t, ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, _, ht⟩
    · rintro (h' | ⟨e, he, ⟨s, t⟩, ht⟩)
      · exact Or.inl h'
      · rcases lt_trichotomy s 0 with hs | hs | hs
        · exact Or.inl ⟨_, (h e he).2, ht ▸ K.νneg e s t hs⟩
        · subst hs; exact Or.inr ⟨e, he, t, ht⟩
        · exact Or.inl ⟨_, (h e he).1, ht ▸ K.νpos e s t hs⟩
  rw [this]
  exact (isOpen_biUnion fun m _ => T_open K m).union (isOpen_biUnion fun e _ => (K.νemb e).isOpen_range)

lemma quarter (r : ℝ) (hr : 0 < r) : IsPreconnected {z : ℝ × ℝ | |z.1| < r ∧ |z.2| < r ∧ z ≠ 0} := by
  have h1 : IsPreconnected (Ioo 0 r ×ˢ Ioo (-r) r) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h2 : IsPreconnected (Ioo (-r) r ×ˢ Ioo 0 r) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h3 : IsPreconnected (Ioo (-r) 0 ×ˢ Ioo (-r) r) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h4 : IsPreconnected (Ioo (-r) r ×ˢ Ioo (-r) 0) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h12 := h1.union (r / 2, r / 2) (by constructor <;> constructor <;> simp <;> linarith)
    (by constructor <;> constructor <;> simp <;> linarith) h2
  have h123 := h12.union (-(r / 2), r / 2) (Or.inr (by constructor <;> constructor <;> simp <;> linarith))
    (by constructor <;> constructor <;> simp <;> linarith) h3
  have h1234 := h123.union (-(r / 2), -(r / 2)) (Or.inr (by constructor <;> constructor <;> simp <;> linarith))
    (by constructor <;> constructor <;> simp <;> linarith) h4
  convert h1234 using 1
  ext ⟨x, y⟩
  simp only [mem_setOf_eq, mem_union, mem_prod, mem_Ioo, abs_lt, ne_eq, Prod.mk_eq_zero, not_and_or]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h | h⟩
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl (Or.inr ⟨⟨a, h⟩, c, d⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨h, b⟩, c, d⟩))
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr ⟨⟨a, b⟩, c, h⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨a, b⟩, h, d⟩))
  · rintro (((⟨⟨a, b⟩, c, d⟩ | ⟨⟨a, b⟩, c, d⟩) | ⟨⟨a, b⟩, c, d⟩) | ⟨⟨a, b⟩, c, d⟩)
    · exact ⟨⟨by linarith, b⟩, ⟨c, d⟩, Or.inl a.ne'⟩
    · exact ⟨⟨a, b⟩, ⟨by linarith, d⟩, Or.inr c.ne'⟩
    · exact ⟨⟨a, by linarith⟩, ⟨c, d⟩, Or.inl b.ne⟩
    · exact ⟨⟨a, b⟩, ⟨c, by linarith⟩, Or.inr d.ne⟩

lemma punct [T2Space S] (K : Cells S) (i : K.V) : ∃ P : Set S, IsPreconnected P ∧
    (∀ x ∈ P, ∀ j, K.v j ≠ x) ∧ insert (K.v i) P ∈ 𝓝 (K.v i) ∧ K.v i ∈ closure P := by
  have := K.finV
  obtain ⟨μ, hμ, h0⟩ := K.vchart i
  have hN : (range K.v \ {K.v i})ᶜ ∈ 𝓝 (μ 0) := by
    rw [h0]
    exact ((finite_range K.v).subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hμ.continuous.continuousAt hN)
  have hbox : ball (0 : ℝ × ℝ) r = {z | |z.1| < r ∧ |z.2| < r} := by
    ext z
    simp [Prod.norm_def, max_lt_iff]
  have hP : {z : ℝ × ℝ | |z.1| < r ∧ |z.2| < r ∧ z ≠ 0} = ball 0 r ∩ {0}ᶜ := by
    rw [hbox]; ext z; simp [and_assoc]
  refine ⟨μ '' {z | |z.1| < r ∧ |z.2| < r ∧ z ≠ 0}, (quarter r hr).image _ hμ.continuous.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ j hj
    rw [hP] at hz
    refine hb hz.1 ⟨⟨j, hj⟩, ?_⟩
    rw [mem_singleton_iff, ← h0]
    exact fun h => hz.2 (hμ.injective h)
  · rw [← h0, hP]
    refine mem_of_superset (hμ.isOpenMap.image_mem_nhds (ball_mem_nhds 0 hr)) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : z = 0
    · subst h; exact mem_insert _ _
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
  · rw [← h0, hP]
    refine image_closure_subset_closure_image hμ.continuous ⟨0, ?_, rfl⟩
    exact (dense_compl_singleton (0 : ℝ × ℝ)).open_subset_closure_inter isOpen_ball (mem_ball_self hr)

lemma dual [T2Space S] [ConnectedSpace S] (K : Cells S) (A : Set K.M) (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    ∃ e, (K.mp e ∈ A ∧ K.mn e ∉ A) ∨ (K.mp e ∉ A ∧ K.mn e ∈ A) := by
  by_contra hno
  push Not at hno
  have hs : ∀ e, K.mp e ∈ A ↔ K.mn e ∈ A := fun e => ⟨fun h => (hno e).1 h, fun h => by
    by_contra h'; exact (hno e).2 h' h⟩
  set W := G K A {e | K.mp e ∈ A} with hW
  set W' := G K Aᶜ {e | K.mp e ∉ A} with hW'
  have oW : IsOpen W := G_open K _ _ fun e he => ⟨he, (hs e).1 he⟩
  have oW' : IsOpen W' := G_open K _ _ fun e he => ⟨he, fun h => he ((hs e).2 h)⟩
  have dW : ∀ x, x ∈ W → x ∈ W' → False := by
    rintro x (⟨m, hm, hx⟩ | ⟨e, he, t, rfl⟩) (⟨m', hm', hx'⟩ | ⟨e', he', t', hx'⟩)
    · exact hm' (K.Tdisj _ _ _ hx hx' ▸ hm)
    · subst hx'; exact K.OT _ _ _ hx
    · exact K.OT _ _ _ hx'
    · exact he' (K.OO _ _ _ _ hx' ▸ he)
  have cW : ∀ x, (∀ j, K.v j ≠ x) → x ∈ W ∪ W' := by
    intro x hx
    rcases K.cover x with ⟨i, hi⟩ | ⟨e, t, he⟩ | ⟨m, hm⟩
    · exact (hx i hi).elim
    · by_cases h : K.mp e ∈ A
      · exact Or.inl (Or.inr ⟨e, h, t, he⟩)
      · exact Or.inr (Or.inr ⟨e, h, t, he⟩)
    · by_cases h : m ∈ A
      · exact Or.inl (Or.inl ⟨m, h, hm⟩)
      · exact Or.inr (Or.inl ⟨m, h, hm⟩)
  have hside : ∀ i, ∃ P : Set S, (P ⊆ W ∨ P ⊆ W') ∧ insert (K.v i) P ∈ 𝓝 (K.v i) ∧ K.v i ∈ closure P := by
    intro i
    obtain ⟨P, hP, hv, hn, hc⟩ := punct K i
    refine ⟨P, ?_, hn, hc⟩
    exact hP.subset_or_subset oW oW' (disjoint_left.2 dW) fun x hx => cW x (hv x hx)
  have vW : ∀ i, K.v i ∉ W := by
    rintro i (⟨m, _, h⟩ | ⟨e, _, t, h⟩)
    · exact K.vT _ _ h
    · exact K.vO _ _ _ h.symm
  have vW' : ∀ i, K.v i ∉ W' := by
    rintro i (⟨m, _, h⟩ | ⟨e, _, t, h⟩)
    · exact K.vT _ _ h
    · exact K.vO _ _ _ h.symm
  have hcov : ∀ x, x ∈ closure W ∨ x ∈ closure W' := by
    intro x
    by_cases hx : ∃ i, K.v i = x
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨P, hP | hP, _, hc⟩ := hside i
      · exact Or.inl (closure_mono hP hc)
      · exact Or.inr (closure_mono hP hc)
    · push Not at hx
      rcases cW x hx with h | h
      · exact Or.inl (subset_closure h)
      · exact Or.inr (subset_closure h)
  have hdis : ∀ x, x ∈ closure W → x ∈ closure W' → False := by
    intro x h1 h2
    by_cases hx : ∃ i, K.v i = x
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨P, hP, hn, _⟩ := hside i
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 h1 _ hn
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 h2 _ hn
      have hy2 : y ∈ P := by
        rcases hy with rfl | hy
        · exact (vW i hy').elim
        · exact hy
      have hz2 : z ∈ P := by
        rcases hz with rfl | hz
        · exact (vW' i hz').elim
        · exact hz
      rcases hP with hP | hP
      · exact dW z (hP hz2) hz'
      · exact dW y hy' (hP hy2)
    · push Not at hx
      rcases cW x hx with h | h
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h2 W oW h
        exact dW y hy hy'
      · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h1 W' oW' h
        exact dW y hy' hy
  have hcl : IsClopen (closure W) := by
    refine ⟨isClosed_closure, ?_⟩
    have : closure W = (closure W')ᶜ := by
      ext x
      exact ⟨fun h h' => hdis x h h', fun h => (hcov x).resolve_right h⟩
    rw [this]; exact isClosed_closure.isOpen_compl
  obtain ⟨m, hm⟩ := hA
  obtain ⟨m', hm'⟩ := hA'
  obtain ⟨x, hx⟩ := T_ne K m
  obtain ⟨x', hx'⟩ := T_ne K m'
  have h1 : closure W = univ := hcl.eq_univ ⟨x, subset_closure (Or.inl ⟨m, hm, hx⟩)⟩
  exact hdis x' (h1 ▸ mem_univ _) (subset_closure (Or.inl ⟨m', hm', hx'⟩))

lemma grow [CompactSpace S] [T2Space S] (K : Cells S) (A : Set K.M) (Q : Set K.O)
    (hQ : ∀ e ∈ Q, K.mp e ∈ A ∧ K.mn e ∈ A) (hD : Disc (G K A Q)) (e : K.O) (he : e ∉ Q)
    (hsides : ∀ e' ∈ insert e Q, K.mp e' ∈ insert (K.mp e) (insert (K.mn e) A) ∧ K.mn e' ∈ insert (K.mp e) (insert (K.mn e) A))
    (N : ℝ × ℝ → S) (hN : IsOpenEmbedding N) (h0 : ∀ t, N (0, t) = K.ν e (0, t)) (m n : K.M)
    (hmn : insert (K.mp e) (insert (K.mn e) A) = insert m A)
    (hpos : ∀ h t, 0 < h → N (h, t) ∈ K.T m) (hneg : ∀ h t, h < 0 → N (h, t) ∈ K.T n) (hn : n ∈ A) (hm : m ∉ A)
    (μ κ : ℝ × ℝ → S) (hμ : IsOpenEmbedding μ) (hκ : IsOpenEmbedding κ) (rμ : range μ = K.T m)
    (rκ : range κ = K.T m \ (μ '' ray)) (hκN : κ '' {z | z.1 < 0} = N '' {z | 0 < z.1})
    (hcl : ∀ t, K.ν e (0, t) ∉ closure (μ '' ray)) : Disc (G K (insert m A) (insert e Q)) := by
  have hTG : ∀ x, x ∈ K.T m → x ∉ G K A Q := by
    rintro x hx (⟨m', hm', hx'⟩ | ⟨e', he', t, rfl⟩)
    · exact hm (K.Tdisj _ _ _ hx hx' ▸ hm')
    · exact K.OT _ _ _ hx
  have D1 : Disc (G K A Q ∪ range N) := by
    refine disc_strip _ hD N hN ?_
    ext ⟨h, t⟩
    simp only [mem_preimage, mem_setOf_eq]
    constructor
    · intro hx
      by_contra hh
      rcases (not_lt.1 hh).eq_or_lt with hh | hh
      · subst hh
        rw [h0] at hx
        rcases hx with ⟨m', _, hx'⟩ | ⟨e', he', t', hx'⟩
        · exact K.OT _ _ _ hx'
        · exact he (K.OO _ _ _ _ hx' ▸ he')
      · exact hTG _ (hpos h t hh) hx
    · intro hh; exact Or.inl ⟨n, hn, hneg h t hh⟩
  have D2 : Disc ((G K A Q ∪ range N) ∪ range κ) := by
    refine disc_strip _ D1 κ hκ ?_
    ext z
    have hz : κ z ∈ K.T m := (rκ ▸ mem_range_self z : κ z ∈ K.T m \ (μ '' ray)).1
    simp only [mem_preimage, mem_setOf_eq]
    constructor
    · rintro (hx | ⟨⟨h, t⟩, hx⟩)
      · exact (hTG _ hz hx).elim
      · rcases lt_trichotomy h 0 with hh | hh | hh
        · exact (hm (K.Tdisj _ _ _ hz (hx ▸ hneg h t hh) ▸ hn)).elim
        · subst hh; rw [h0] at hx; exact (K.OT _ _ _ (hx ▸ hz)).elim
        · have : κ z ∈ κ '' {z | z.1 < 0} := by rw [hκN]; exact ⟨_, hh, hx⟩
          obtain ⟨w, hw, hw'⟩ := this
          rw [← hκ.injective hw']; exact hw
    · intro hh
      have : κ z ∈ N '' {z | 0 < z.1} := by rw [← hκN]; exact ⟨z, hh, rfl⟩
      obtain ⟨w, _, hw⟩ := this
      exact Or.inr ⟨w, hw⟩
  have hρT : μ '' ray ⊆ K.T m := by rw [← rμ]; exact image_subset_range _ _
  refine disc_ray _ ?_ μ hμ ?_ ?_ ?_
  · refine G_open K _ _ ?_
    rw [← hmn]; exact hsides
  · intro x hx; exact Or.inl ⟨m, mem_insert _ _, hρT hx⟩
  · rintro x ⟨hx, hx'⟩
    by_cases hxT : x ∈ K.T m
    · rw [← rμ] at hxT
      obtain ⟨z, rfl⟩ := hxT
      have rc : IsClosed ray := isClosed_Ici.prod isClosed_singleton
      have : z ∈ closure ray := by
        rw [hμ.isEmbedding.closure_eq_preimage_closure_image]; exact hx
      rw [rc.closure_eq] at this
      exact ⟨z, this, rfl⟩
    · have hxG : x ∉ G K A Q := by
        intro h
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ hD.1 h
        exact hTG y (hρT hy') hy
      rcases hx' with ⟨m', hm' | hm', h⟩ | ⟨e', he' | he', t, rfl⟩
      · subst hm'; exact (hxT h).elim
      · exact (hxG (Or.inl ⟨m', hm', h⟩)).elim
      · subst he'; exact (hcl t hx).elim
      · exact (hxG (Or.inr ⟨e', he', t, rfl⟩)).elim
  · convert D2 using 1
    ext x
    constructor
    · rintro ⟨⟨m', hm' | hm', h⟩ | ⟨e', he' | he', t, rfl⟩, hx⟩
      · subst hm'; exact Or.inr (rκ ▸ ⟨h, hx⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨m', hm', h⟩))
      · subst he'; exact Or.inl (Or.inr ⟨_, h0 t⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨e', he', t, rfl⟩))
    · rintro ((hx | ⟨⟨h, t⟩, rfl⟩) | hx)
      · refine ⟨?_, fun h => hTG x (hρT h) hx⟩
        rcases hx with ⟨m', hm', h⟩ | ⟨e', he', t, rfl⟩
        · exact Or.inl ⟨m', Or.inr hm', h⟩
        · exact Or.inr ⟨e', Or.inr he', t, rfl⟩
      · rcases lt_trichotomy h 0 with hh | hh | hh
        · exact ⟨Or.inl ⟨n, Or.inr hn, hneg h t hh⟩, fun h' => hm (K.Tdisj _ _ _ (hρT h') (hneg h t hh) ▸ hn)⟩
        · subst hh; rw [h0]
          exact ⟨Or.inr ⟨e, mem_insert _ _, t, rfl⟩, fun h' => K.OT _ _ _ (hρT h')⟩
        · have : N (h, t) ∈ κ '' {z | z.1 < 0} := by rw [hκN]; exact ⟨_, hh, rfl⟩
          have h2 : N (h, t) ∈ K.T m \ (μ '' ray) := rκ ▸ image_subset_range _ _ this
          exact ⟨Or.inl ⟨m, mem_insert _ _, h2.1⟩, h2.2⟩
      · rw [rκ] at hx
        exact ⟨Or.inl ⟨m, mem_insert _ _, hx.1⟩, hx.2⟩

lemma full [CompactSpace S] [T2Space S] [ConnectedSpace S] (K : Cells S) :
    ∃ Q : Set K.O, Disc (G K univ Q) := by
  have := K.finM
  have := K.finV
  have hM : Nonempty K.M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    have hv : ∀ x, ∃ i, K.v i = x := by
      intro x
      rcases K.cover x with h | ⟨e, _⟩ | ⟨m, _⟩
      · exact h
      · exact hM.elim (K.mp e)
      · exact hM.elim m
    have hf : Finite S := Finite.of_surjective K.v hv
    obtain ⟨i, _⟩ := hv (Classical.arbitrary S)
    obtain ⟨μ, hμ, _⟩ := K.vchart i
    exact not_finite_iff_infinite.2 (inferInstance : Infinite (ℝ × ℝ)) (Finite.of_injective μ hμ.injective)
  obtain ⟨m0⟩ := hM
  set F : Set (Set K.M) := {A | A.Nonempty ∧ ∃ Q : Set K.O, (∀ e ∈ Q, K.mp e ∈ A ∧ K.mn e ∈ A) ∧ Disc (G K A Q)}
  have hF : F.Nonempty := by
    refine ⟨{m0}, singleton_nonempty _, ∅, by simp, ?_⟩
    have : G K {m0} ∅ = K.T m0 := by ext x; simp [G]
    rw [this]
    obtain ⟨μ, hμ, hr⟩ := K.Tchart m0
    refine ⟨T_open K m0, ?_⟩
    rw [← hr]
    exact ⟨hμ.isEmbedding.toHomeomorph⟩
  obtain ⟨A, ⟨hA, Q, hQ, hD⟩, hmax⟩ := (toFinite F).exists_maximal hF
  have hbig : ∀ B Q', (∀ e ∈ Q', K.mp e ∈ B ∧ K.mn e ∈ B) → Disc (G K B Q') → A ⊆ B → B ⊆ A :=
    fun B Q' h1 h2 h3 => hmax ⟨hA.mono h3, Q', h1, h2⟩ h3
  suffices hu : A = univ by exact ⟨Q, hu ▸ hD⟩
  by_contra hu
  obtain ⟨e, h | h⟩ := dual K A hA (nonempty_compl.2 hu)
  · have he : e ∉ Q := fun h' => h.2 (hQ e h').2
    have hs : ∀ e' ∈ insert e Q, K.mp e' ∈ insert (K.mp e) (insert (K.mn e) A) ∧
        K.mn e' ∈ insert (K.mp e) (insert (K.mn e) A) := by
      rintro e' (rfl | he')
      · simp
      · exact ⟨Or.inr (Or.inr (hQ e' he').1), Or.inr (Or.inr (hQ e' he').2)⟩
    have hmn : insert (K.mp e) (insert (K.mn e) A) = insert (K.mn e) A :=
      insert_eq_of_mem (Or.inr h.1)
    obtain ⟨μ, κ, h1, h2, h3, h4, h5, h6⟩ := K.faceneg e
    let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
    have hH : ∀ a b, H (a, b) = (-a, b) := fun a b => rfl
    have := grow K A Q hQ hD e he hs (K.ν e ∘ H) ((K.νemb e).comp H.isOpenEmbedding)
      (fun t => by simp [hH]) (K.mn e) (K.mp e) hmn
      (fun a b hh => by simp only [Function.comp, hH]; exact K.νneg e _ _ (by linarith))
      (fun a b hh => by simp only [Function.comp, hH]; exact K.νpos e _ _ (by linarith))
      h.1 h.2 μ κ h1 h2 h3 h4 (by
        rw [h5]; ext x; constructor
        · rintro ⟨⟨a, b⟩, hh, rfl⟩
          exact ⟨(-a, b), by simpa using hh, by simp [hH]⟩
        · rintro ⟨⟨a, b⟩, hh, rfl⟩
          exact ⟨(-a, b), by simpa using hh, by simp [hH]⟩) h6
    rw [← hmn] at this
    exact h.2 (hbig _ _ hs this (fun x hx => Or.inr (Or.inr hx)) (Or.inr (mem_insert _ _)))
  · have he : e ∉ Q := fun h' => h.1 (hQ e h').1
    have hs : ∀ e' ∈ insert e Q, K.mp e' ∈ insert (K.mp e) (insert (K.mn e) A) ∧
        K.mn e' ∈ insert (K.mp e) (insert (K.mn e) A) := by
      rintro e' (rfl | he')
      · simp
      · exact ⟨Or.inr (Or.inr (hQ e' he').1), Or.inr (Or.inr (hQ e' he').2)⟩
    have hmn : insert (K.mp e) (insert (K.mn e) A) = insert (K.mp e) A := by
      rw [insert_eq_of_mem h.2]
    obtain ⟨μ, κ, h1, h2, h3, h4, h5, h6⟩ := K.facepos e
    have := grow K A Q hQ hD e he hs (K.ν e) (K.νemb e) (fun t => rfl) (K.mp e) (K.mn e) hmn
      (K.νpos e) (K.νneg e) h.2 h.1 μ κ h1 h2 h3 h4 h5 h6
    rw [← hmn] at this
    exact h.1 (hbig _ _ hs this (fun x hx => Or.inr (Or.inr hx)) (mem_insert _ _))
end grow
end H9

namespace H9
open MF
open H8

section loops
variable {S : Type} [TopologicalSpace S]

lemma tail (g : ℝ → S) (hg : Continuous g) (y : S) (h : Tendsto g atTop (𝓝 y)) (c : ℝ) :
    JoinedIn (insert y (g '' Ici c)) (g c) y := by
  classical
  refine JoinedIn.ofLine (f := Function.update (fun s => g (c - 1 + (1 - s)⁻¹)) 1 y) ?_ ?_ ?_ ?_
  · rw [continuousOn_update_iff]
    constructor
    · refine hg.comp_continuousOn (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).inv₀ ?_))
      rintro x ⟨_, hx⟩ h0
      exact hx (by change 1 - x = 0 at h0; rw [mem_singleton_iff]; linarith)
    · intro _
      refine h.comp (tendsto_atTop_add_const_left _ _ (tendsto_inv_nhdsGT_zero.comp ?_))
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : s ≠ 1 := hs.2
        exact sub_pos.2 (lt_of_le_of_ne hs.1.2 this)
  · rw [Function.update_of_ne (by norm_num)]; simp
  · simp
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h1 : s = 1
    · subst h1; simp
    · rw [Function.update_of_ne h1]
      refine Or.inr ⟨_, ?_, rfl⟩
      have h2 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 h1)
      have : 1 ≤ (1 - s)⁻¹ := (one_le_inv₀ h2).2 (by linarith [hs.1])
      simp only [mem_Ici]; linarith

lemma loop (g : ℝ → S) (hg : Continuous g) (F : Set S) (h : JoinedIn F (g (1 / 4)) (g (-(1 / 4)))) :
    ∃ C : ℝ → S, Continuous C ∧ (∀ t, C (t + 1) = C t) ∧ (∀ t, |t| < 1 / 4 → C t = g t) ∧
      ∀ t, (∃ s, ∃ n : ℤ, C t = g s ∧ |s| ≤ 1 / 4 ∧ t = s + n) ∨ C t ∈ F := by
  obtain ⟨γ, hγ⟩ := h
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let f : ℝ → S := fun t => if t ≤ 1 / 4 then g t else γ.extend ((t - 1 / 4) * 2)
  have hf : Continuous f := by
    refine Continuous.if_le hg (γ.continuous_extend.comp (by fun_prop)) continuous_id continuous_const ?_
    intro t ht
    change t = 1 / 4 at ht
    subst ht; simp
  have hf1 : ∀ t, t ≤ 1 / 4 → f t = g t := fun t ht => if_pos ht
  have hf2 : ∀ t, ¬ t ≤ 1 / 4 → f t ∈ F := by
    intro t ht
    have : f t = γ.extend ((t - 1 / 4) * 2) := if_neg ht
    rw [this]
    have : γ.extend ((t - 1 / 4) * 2) ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self _
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact hγ u
  have hend : f (-(1 / 4)) = f (-(1 / 4) + 1) := by
    rw [hf1 _ (by norm_num)]
    have : f (-(1 / 4) + 1) = γ.extend ((-(1 / 4) + 1 - 1 / 4) * 2) := if_neg (by norm_num)
    rw [this]
    have : ((-(1 / 4) + 1 - 1 / 4) * 2 : ℝ) = 1 := by norm_num
    rw [this]; simp
  let C : ℝ → S := fun t => AddCircle.liftIco (1:ℝ) (-(1 / 4)) f (t : AddCircle (1:ℝ))
  have hC : ∀ t, C (t + 1) = C t := by
    intro t
    show AddCircle.liftIco (1:ℝ) (-(1 / 4)) f ((t + 1 : ℝ) : AddCircle (1:ℝ)) = _
    rw [AddCircle.coe_add_period]
  have hCf : ∀ t, t ∈ Ico (-(1 / 4) : ℝ) (-(1 / 4) + 1) → C t = f t :=
    fun t ht => AddCircle.liftIco_coe_apply ht
  refine ⟨C, (AddCircle.liftIco_continuous hend hf.continuousOn).comp (AddCircle.continuous_mk' 1), hC, ?_, ?_⟩
  · intro t ht
    rw [abs_lt] at ht
    rw [hCf t ⟨ht.1.le, by linarith⟩, hf1 t ht.2.le]
  · intro t
    have hp : Function.Periodic C 1 := hC
    set n : ℤ := ⌊t + 1 / 4⌋ with hn
    have h1 := Int.floor_le (t + 1 / 4)
    have h2 := Int.lt_floor_add_one (t + 1 / 4)
    have h3 : C t = f (t - n) := by
      rw [← hCf (t - n) ⟨by linarith, by linarith⟩]
      have := hp.int_mul n (t - n)
      rw [mul_one, sub_add_cancel] at this
      exact this
    by_cases h4 : t - n ≤ 1 / 4
    · refine Or.inl ⟨t - n, n, h3.trans (hf1 _ h4), abs_le.2 ⟨by linarith, h4⟩, by ring⟩
    · exact Or.inr (h3 ▸ hf2 _ h4)

lemma bridge (K : Cells S) (hK : NoCross K) (Q : Set K.O) (hD : Disc (G K univ Q)) (e : K.O) (he : e ∉ Q)
    (hJ : JoinedIn ((G K univ Q)ᶜ \ {K.ν e (0, 0)}) (K.v (K.a e)) (K.v (K.b e))) : False := by
  have hvG : ∀ i, K.v i ∈ (G K univ Q)ᶜ \ {K.ν e (0, 0)} := by
    intro i
    refine ⟨?_, fun h => K.vO _ _ _ h⟩
    rintro (⟨m, _, h⟩ | ⟨e, _, t, h⟩)
    · exact K.vT _ _ h
    · exact K.vO _ _ _ h.symm
  have hoG : ∀ t, K.ν e (0, t) ∉ G K univ Q := by
    rintro t (⟨m, _, h⟩ | ⟨e', he', t', h⟩)
    · exact K.OT _ _ _ h
    · exact he (K.OO _ _ _ _ h ▸ he')
  have hoF : ∀ t, t ≠ 0 → K.ν e (0, t) ∈ (G K univ Q)ᶜ \ {K.ν e (0, 0)} := by
    intro t ht
    refine ⟨hoG t, fun h => ht ?_⟩
    simpa using (K.νemb e).injective h
  have hG : ∀ t, t ≠ 0 → K.ν e (t, 0) ∈ G K univ Q := by
    intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · exact Or.inl ⟨_, mem_univ _, K.νneg e t 0 h⟩
    · exact Or.inl ⟨_, mem_univ _, K.νpos e t 0 h⟩
  have gc : Continuous fun t : ℝ => K.ν e (0, t) := (K.νemb e).continuous.comp (by fun_prop)
  have gd : Continuous fun t : ℝ => K.ν e (t, 0) := (K.νemb e).continuous.comp (by fun_prop)
  have j1 : JoinedIn ((G K univ Q)ᶜ \ {K.ν e (0, 0)}) (K.ν e (0, 1 / 4)) (K.v (K.b e)) := by
    refine (tail _ gc _ (K.limb e) (1 / 4)).mono ?_
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact hvG _
    · exact hoF t (by rw [mem_Ici] at ht; linarith)
  have j2 : JoinedIn ((G K univ Q)ᶜ \ {K.ν e (0, 0)}) (K.ν e (0, -(1 / 4))) (K.v (K.a e)) := by
    refine (tail (fun t => K.ν e (0, -t)) (gc.comp continuous_neg) _
      ((K.lima e).comp tendsto_neg_atTop_atBot) (1 / 4)).mono ?_
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact hvG _
    · exact hoF (-t) (by rw [mem_Ici] at ht; linarith)
  obtain ⟨C, cC, pC, C0, C1⟩ := loop _ gc _ ((j1.trans hJ.symm).trans j2.symm)
  have hpc : IsPathConnected (G K univ Q) := by
    obtain ⟨_, ⟨H⟩⟩ := hD
    rw [isPathConnected_iff_pathConnectedSpace]
    exact H.surjective.pathConnectedSpace H.continuous
  obtain ⟨D, cD, pD, D0, D1⟩ := loop _ gd _
    (hpc.joinedIn _ (hG (1 / 4) (by norm_num)) _ (hG (-(1 / 4)) (by norm_num)))
  refine hK e C D cC cD pC pD ⟨1 / 4, by norm_num, fun t ht => ⟨C0 t ht, D0 t ht⟩⟩ ?_
  intro s t hst
  rcases C1 s with ⟨s', n, h1, _, h2⟩ | h1 <;> rcases D1 t with ⟨t', m, h3, _, h4⟩ | h3
  · rw [h1, h3] at hst
    have := (K.νemb e).injective hst
    simp only [Prod.mk.injEq] at this
    exact ⟨⟨n, by rw [h2, this.2, zero_add]⟩, ⟨m, by rw [h4, ← this.1, zero_add]⟩⟩
  · rw [← hst, h1] at h3; exact (hoG _ h3).elim
  · rw [hst, h3] at h1
    by_cases h0 : t' = 0
    · subst h0; exact (h1.2 rfl).elim
    · exact (h1.1 (hG t' h0)).elim
  · exact (h1.1 (hst ▸ h3)).elim
end loops

section graph
variable {V O : Type} (a b : O → V)

def Ends (e : O) (x y : V) : Prop := (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)
def Adj (P : Set O) (x y : V) : Prop := ∃ e ∈ P, Ends a b e x y

lemma ends_symm {e : O} {x y : V} (h : Ends a b e x y) : Ends a b e y x := h.symm
lemma rtg_symm {P : Set O} {x y : V} (h : Relation.ReflTransGen (Adj a b P) x y) :
    Relation.ReflTransGen (Adj a b P) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => obtain ⟨e, he, h⟩ := h; exact .head ⟨e, he, h.symm⟩ ih

lemma leaf [Finite O] (P : Set O) (hbr : ∀ e ∈ P, ∀ x y, Ends a b e x y →
    ¬ Relation.ReflTransGen (Adj a b (P \ {e})) x y) (e : O) (x y : V) (he : e ∈ P) (hx : Ends a b e x y) :
    ∃ e ∈ P, ∃ x y, Ends a b e x y ∧ ∀ e' ∈ P, e' ≠ e → a e' ≠ x ∧ b e' ≠ x := by
  induction hN : ({e' | e' ∈ P ∧ e' ≠ e ∧ Relation.ReflTransGen (Adj a b (P \ {e})) x (a e')}).ncard
    using Nat.strong_induction_on generalizing e x y with
  | _ N ih =>
  by_cases hinc : ∃ e1 ∈ P, e1 ≠ e ∧ (a e1 = x ∨ b e1 = x)
  swap
  · push Not at hinc
    exact ⟨e, he, x, y, hx, hinc⟩
  obtain ⟨e1, h1, hne, hi⟩ := hinc
  have hy1 : ∃ y1, Ends a b e1 x y1 := by
    rcases hi with h | h
    · exact ⟨b e1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨a e1, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨y1, hy1⟩ := hy1
  have key : ∀ z, Relation.ReflTransGen (Adj a b (P \ {e1})) y1 z →
      Relation.ReflTransGen (Adj a b (P \ {e})) y1 z := by
    intro z hz
    induction hz with
    | refl => exact .refl
    | @tail u w hu hs ih2 =>
      obtain ⟨e3, h3, hs⟩ := hs
      by_cases h : e3 = e
      · exfalso
        subst h
        have hux : u = x ∨ w = x := by
          rcases hs with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hx with ⟨p', q'⟩ | ⟨p', q'⟩
          · exact Or.inl (p ▸ p')
          · exact Or.inr (q ▸ q')
          · exact Or.inr (p ▸ p')
          · exact Or.inl (q ▸ q')
        rcases hux with rfl | rfl
        · exact hbr e1 h1 _ _ hy1.symm hu
        · exact hbr e1 h1 _ _ hy1.symm (hu.tail ⟨e3, h3, hs⟩)
      · exact ih2.tail ⟨e3, ⟨h3.1, h⟩, hs⟩
  have hstep : Relation.ReflTransGen (Adj a b (P \ {e})) x y1 := .single ⟨e1, ⟨h1, hne⟩, hy1⟩
  refine ih _ ?_ e1 y1 x h1 hy1.symm rfl
  rw [← hN]
  refine ncard_lt_ncard ?_ (toFinite _)
  refine ⟨?_, ?_⟩
  · rintro e2 ⟨h2, h2', h2''⟩
    refine ⟨h2, ?_, hstep.trans (key _ h2'')⟩
    rintro rfl
    rcases hx with ⟨p, _⟩ | ⟨p, q⟩
    · rw [p] at h2''; exact hbr e1 h1 _ _ hy1.symm h2''
    · exact hbr e1 h1 _ _ hy1.symm (h2''.tail ⟨e2, ⟨h2, h2'⟩, Or.inl ⟨rfl, q⟩⟩)
  · intro hsub
    have : e1 ∈ {e' | e' ∈ P ∧ e' ≠ e ∧ Relation.ReflTransGen (Adj a b (P \ {e})) x (a e')} := by
      refine ⟨h1, hne, ?_⟩
      rcases hy1 with ⟨p, _⟩ | ⟨p, _⟩
      · rw [p]
      · rw [p]; exact hstep
    exact (hsub this).2.1 rfl
end graph

section close
variable {S : Type} [TopologicalSpace S]

def Γ (K : Cells S) (V : Set K.V) (P : Set K.O) : Set S :=
  {x | (∃ i ∈ V, K.v i = x) ∨ ∃ e ∈ P, ∃ t, K.ν e (0, t) = x}

lemma edge_closure [T2Space S] (g : ℝ → S) (hg : Continuous g) (p q : S) (hp : Tendsto g atBot (𝓝 p))
    (hq : Tendsto g atTop (𝓝 q)) (x : S) (hx : x ∈ closure (range g)) : x = p ∨ x = q ∨ x ∈ range g := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨u1, v1, ou1, ov1, hu1, hv1, d1⟩ := t2_separation h1
  obtain ⟨u2, v2, ou2, ov2, hu2, hv2, d2⟩ := t2_separation h2
  obtain ⟨A, hA⟩ := eventually_atBot.1 (hp.eventually (ov1.mem_nhds hv1))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hq.eventually (ov2.mem_nhds hv2))
  have hs : (u1 ∩ u2) ∩ range g ⊆ g '' Icc A B := by
    rintro _ ⟨⟨k1, k2⟩, t, rfl⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra h; exact disjoint_left.1 d1 k1 (hA t (not_le.1 h).le)
    · by_contra h; exact disjoint_left.1 d2 k2 (hB t (not_le.1 h).le)
  have h4 := (ou1.inter ou2).inter_closure ⟨⟨hu1, hu2⟩, hx⟩
  have h5 := closure_minimal hs (isCompact_Icc.image hg).isClosed h4
  exact h3 (image_subset_range _ _ h5)

lemma ocl [T2Space S] (K : Cells S) (e : K.O) (x : S) (hx : x ∈ closure (range fun t => K.ν e (0, t))) :
    x = K.v (K.a e) ∨ x = K.v (K.b e) ∨ x ∈ range fun t => K.ν e (0, t) :=
  edge_closure _ ((K.νemb e).continuous.comp (by fun_prop)) _ _ (K.lima e) (K.limb e) x hx

lemma Γ_closed [T2Space S] (K : Cells S) (V : Set K.V) (P : Set K.O) (h : ∀ e ∈ P, K.a e ∈ V ∧ K.b e ∈ V) :
    IsClosed (Γ K V P) := by
  have := K.finV
  have := K.finO
  have hE : Γ K V P = K.v '' V ∪ ⋃ e ∈ P, closure (range fun t => K.ν e (0, t)) := by
    ext x
    simp only [Γ, mem_setOf_eq, mem_union, mem_iUnion, exists_prop, mem_image]
    constructor
    · rintro (h' | ⟨e, he, t, ht⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨e, he, subset_closure ⟨t, ht⟩⟩
    · rintro (h' | ⟨e, he, ht⟩)
      · exact Or.inl h'
      · rcases ocl K e x ht with rfl | rfl | ⟨t, ht⟩
        · exact Or.inl ⟨_, (h e he).1, rfl⟩
        · exact Or.inl ⟨_, (h e he).2, rfl⟩
        · exact Or.inr ⟨e, he, t, ht⟩
  rw [hE]
  exact ((toFinite V).image _).isClosed.union ((toFinite P).isClosed_biUnion fun e _ => isClosed_closure)

lemma peel [CompactSpace S] [T2Space S] (K : Cells S) (V : Set K.V) (P : Set K.O)
    (h : ∀ e ∈ P, K.a e ∈ V ∧ K.b e ∈ V) (hD : Disc (Γ K V P)ᶜ) (e : K.O) (he : e ∈ P) (x y : K.V)
    (hxy : Ends K.a K.b e x y) (hne : x ≠ y) (hl : ∀ e' ∈ P, e' ≠ e → K.a e' ≠ x ∧ K.b e' ≠ x) :
    (∀ e' ∈ P \ {e}, K.a e' ∈ V \ {x} ∧ K.b e' ∈ V \ {x}) ∧ Disc (Γ K (V \ {x}) (P \ {e}))ᶜ := by
  have h' : ∀ e' ∈ P \ {e}, K.a e' ∈ V \ {x} ∧ K.b e' ∈ V \ {x} := fun e' he' =>
    ⟨⟨(h e' he'.1).1, (hl e' he'.1 he'.2).1⟩, ⟨(h e' he'.1).2, (hl e' he'.1 he'.2).2⟩⟩
  refine ⟨h', ?_⟩
  have hxV : x ∈ V := by rcases hxy with ⟨p, _⟩ | ⟨_, p⟩ <;> rw [← p]; exacts [(h e he).1, (h e he).2]
  have hyV : y ∈ V := by rcases hxy with ⟨_, p⟩ | ⟨p, _⟩ <;> rw [← p]; exacts [(h e he).2, (h e he).1]
  have hμ : ∃ μ : ℝ × ℝ → S, IsOpenEmbedding μ ∧ μ '' ray = insert (K.v x) (range fun t => K.ν e (0, t)) := by
    rcases hxy with ⟨p, _⟩ | ⟨_, p⟩ <;> rw [← p]
    · obtain ⟨μ, h1, _, h2⟩ := K.raya e; exact ⟨μ, h1, h2⟩
    · obtain ⟨μ, h1, _, h2⟩ := K.rayb e; exact ⟨μ, h1, h2⟩
  obtain ⟨μ, hμ, hr⟩ := hμ
  have hxΓ : K.v x ∉ Γ K (V \ {x}) (P \ {e}) := by
    rintro (⟨i, hi, hi'⟩ | ⟨e', _, t, ht⟩)
    · exact hi.2 (K.vinj hi')
    · exact K.vO _ _ _ ht.symm
  have hoΓ : ∀ t, K.ν e (0, t) ∉ Γ K (V \ {x}) (P \ {e}) := by
    rintro t (⟨i, hi, hi'⟩ | ⟨e', he', t', ht⟩)
    · exact K.vO _ _ _ hi'
    · exact he'.2 (K.OO _ _ _ _ ht)
  refine disc_ray _ (Γ_closed K _ _ h').isOpen_compl μ hμ ?_ ?_ ?_
  · rw [hr]
    rintro _ (rfl | ⟨t, rfl⟩)
    · exact hxΓ
    · exact hoΓ t
  · rw [hr, insert_eq, closure_union, closure_singleton]
    rintro z ⟨hz | hz, hz'⟩
    · exact Or.inl hz
    · have h2 : z = K.v x ∨ z = K.v y ∨ z ∈ range fun t => K.ν e (0, t) := by
        rcases ocl K e z hz with h3 | h3 | h3 <;> rcases hxy with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [h3, p, q]
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact (hz' (Or.inl ⟨y, ⟨hyV, hne.symm⟩, h2.symm⟩)).elim
      · exact Or.inr h2
  · convert hD using 1
    rw [hr]
    ext z
    constructor
    · rintro ⟨h1, h2⟩ (⟨i, hi, rfl⟩ | ⟨e', he', t, rfl⟩)
      · by_cases hix : i = x
        · subst hix; exact h2 (mem_insert _ _)
        · exact h1 (Or.inl ⟨i, ⟨hi, hix⟩, rfl⟩)
      · by_cases hee : e' = e
        · subst hee; exact h2 (Or.inr ⟨t, rfl⟩)
        · exact h1 (Or.inr ⟨e', ⟨he', hee⟩, t, rfl⟩)
    · intro h1
      refine ⟨?_, ?_⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨e', he', t, rfl⟩)
        · exact h1 (Or.inl ⟨i, hi.1, rfl⟩)
        · exact h1 (Or.inr ⟨e', he'.1, t, rfl⟩)
      · rintro (rfl | ⟨t, rfl⟩)
        · exact h1 (Or.inl ⟨x, hxV, rfl⟩)
        · exact h1 (Or.inr ⟨e, he, t, rfl⟩)

lemma peelall [CompactSpace S] [T2Space S] (K : Cells S) (P0 : Set K.O)
    (hbr : ∀ e ∈ P0, ∀ x y, Ends K.a K.b e x y → ¬ Relation.ReflTransGen (Adj K.a K.b (P0 \ {e})) x y)
    (N : ℕ) : ∀ (V : Set K.V) (P : Set K.O), P.ncard = N → P ⊆ P0 → (∀ e ∈ P, K.a e ∈ V ∧ K.b e ∈ V) →
      Disc (Γ K V P)ᶜ → ∃ V', Disc (Γ K V' ∅)ᶜ := by
  have := K.finO
  induction N with
  | zero =>
    intro V P hP _ _ hD
    rw [ncard_eq_zero (toFinite P)] at hP
    subst hP; exact ⟨V, hD⟩
  | succ N ih =>
    intro V P hP hsub h hD
    have hne : P.Nonempty := by
      rw [← ncard_pos (toFinite P)]; omega
    obtain ⟨e0, he0⟩ := hne
    have hbr' : ∀ e ∈ P, ∀ x y, Ends K.a K.b e x y → ¬ Relation.ReflTransGen (Adj K.a K.b (P \ {e})) x y := by
      intro e he x y hxy hR
      refine hbr e (hsub he) x y hxy (Relation.ReflTransGen.mono ?_ x y hR)
      rintro u w ⟨e', he', hh⟩
      exact ⟨e', ⟨hsub he'.1, he'.2⟩, hh⟩
    obtain ⟨e, he, x, y, hxy, hl⟩ := leaf K.a K.b P hbr' e0 _ _ he0 (Or.inl ⟨rfl, rfl⟩)
    have hxy' : x ≠ y := by
      rintro rfl; exact hbr' e he _ _ hxy .refl
    obtain ⟨h1, h2⟩ := peel K V P h hD e he x y hxy hxy' hl
    refine ih _ _ ?_ (diff_subset.trans hsub) h1 h2
    rw [ncard_diff_singleton_of_mem he, hP]; rfl

end close

theorem C1 (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (K : Cells S) (hK : NoCross K) : Nonempty (S ≃ₜ sphere (0 : E3) 1) := by
  have := K.finV
  obtain ⟨Q, hQ⟩ := full K
  have hΓ : (Γ K univ Qᶜ)ᶜ = G K univ Q := by
    ext x
    constructor
    · intro hx
      rcases K.cover x with ⟨i, hi⟩ | ⟨e, t, he⟩ | ⟨m, hm⟩
      · exact (hx (Or.inl ⟨i, mem_univ _, hi⟩)).elim
      · by_cases h : e ∈ Q
        · exact Or.inr ⟨e, h, t, he⟩
        · exact (hx (Or.inr ⟨e, h, t, he⟩)).elim
      · exact Or.inl ⟨m, mem_univ _, hm⟩
    · rintro (⟨m, _, hm⟩ | ⟨e, he, t, rfl⟩) (⟨i, _, hi⟩ | ⟨e', he', t', hi⟩)
      · exact K.vT _ _ (hi ▸ hm)
      · exact K.OT _ _ _ (hi ▸ hm)
      · exact K.vO _ _ _ hi
      · exact he' (K.OO _ _ _ _ hi ▸ he)
  have hbr : ∀ e ∈ Qᶜ, ∀ x y, Ends K.a K.b e x y →
      ¬ Relation.ReflTransGen (Adj K.a K.b (Qᶜ \ {e})) x y := by
    intro e he x y hxy hR
    have hvF : ∀ i, K.v i ∈ (G K univ Q)ᶜ \ {K.ν e (0, 0)} := by
      intro i
      refine ⟨?_, fun h => K.vO _ _ _ h⟩
      rw [← hΓ, compl_compl]; exact Or.inl ⟨i, mem_univ _, rfl⟩
    have hedge : ∀ e' ∈ Qᶜ \ {e}, JoinedIn ((G K univ Q)ᶜ \ {K.ν e (0, 0)}) (K.v (K.a e')) (K.v (K.b e')) := by
      intro e' he'
      have hoF : ∀ t, K.ν e' (0, t) ∈ (G K univ Q)ᶜ \ {K.ν e (0, 0)} := by
        intro t
        refine ⟨?_, fun h => he'.2 (K.OO _ _ _ _ h)⟩
        rw [← hΓ, compl_compl]; exact Or.inr ⟨e', he'.1, t, rfl⟩
      have gc : Continuous fun t : ℝ => K.ν e' (0, t) := (K.νemb e').continuous.comp (by fun_prop)
      have j1 := tail _ gc _ (K.limb e') 0
      have j2 := tail (fun t => K.ν e' (0, -t)) (gc.comp continuous_neg) _
        ((K.lima e').comp tendsto_neg_atTop_atBot) 0
      simp only [neg_zero] at j2
      refine (j2.mono ?_).symm.trans (j1.mono ?_)
      · rintro _ (rfl | ⟨t, _, rfl⟩)
        exacts [hvF _, hoF _]
      · rintro _ (rfl | ⟨t, _, rfl⟩)
        exacts [hvF _, hoF _]
    have hJ : ∀ z, Relation.ReflTransGen (Adj K.a K.b (Qᶜ \ {e})) x z →
        JoinedIn ((G K univ Q)ᶜ \ {K.ν e (0, 0)}) (K.v x) (K.v z) := by
      intro z hz
      induction hz with
      | refl => exact JoinedIn.refl (hvF x)
      | tail _ hs ih =>
        obtain ⟨e', he', ⟨p, q⟩ | ⟨p, q⟩⟩ := hs
        · have h := hedge e' he'
          rw [p, q] at h; exact ih.trans h
        · have h := hedge e' he'
          rw [p, q] at h; exact ih.trans h.symm
    have := hJ y hR
    rcases hxy with ⟨p, q⟩ | ⟨p, q⟩
    · rw [← p, ← q] at this; exact bridge K hK Q hQ e he this
    · rw [← p, ← q] at this; exact bridge K hK Q hQ e he this.symm
  obtain ⟨V', hV'⟩ := peelall K Qᶜ hbr _ univ Qᶜ rfl subset_rfl (fun e _ => ⟨mem_univ _, mem_univ _⟩) (hΓ.symm ▸ hQ)
  have hfin : (Γ K V' ∅).Finite := by
    refine (finite_range K.v).subset ?_
    rintro x (⟨i, _, h⟩ | ⟨e, he, _⟩)
    · exact ⟨i, h⟩
    · exact he.elim
  obtain ⟨p, hp⟩ := finite_end _ hfin hV'
  exact sphere_end p (hp ▸ hV')
end H9

namespace IF
open MF
theorem B1 (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 : ℝ)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) :
    ∃ c > c0, ∃ u : E3, u ≠ 0 ∧ Nonempty (Loc Ω g c u) :=
  HB1.B1 Ω hΩ g hg hproper c0 hc
theorem B2 (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω) (c : ℝ)
    (hcpt : IsCompact {x | x ∈ Ω ∧ g x = c}) (hreg : ∀ x ∈ Ω, g x = c → fderiv ℝ g x ≠ 0)
    (u : E3) (hu : u ≠ 0) (L : Loc Ω g c u) :
    ∃ Y : Sys {x | x ∈ Ω ∧ g x = c}, ∀ i, ContDiffOn ℝ 1 (fun z => (Y.χ i z : E3)) box ∧
      ∀ z ∈ box, Function.Injective (fderiv ℝ (fun z => (Y.χ i z : E3)) z) :=
  H6.B2 Ω hΩ g hg c hcpt hreg u hu L
theorem C2 (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (Y : Sys S) : ∃ K : Cells S, ∀ e : K.O, ∃ i, ∃ s r ε : ℝ, (s = 1 ∨ s = -1) ∧ 0 < r ∧ 0 < ε ∧
      (∀ t, |t| < ε → (s * Real.exp (-t) / 2, (0:ℝ)) ∈ box ∧ (s / 2, r * t) ∈ box ∧
        K.ν e (0, t) = Y.χ i (s * Real.exp (-t) / 2, 0) ∧ K.ν e (t, 0) = Y.χ i (s / 2, r * t)) :=
  H4.C2 S Y
theorem C1 (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (K : Cells S) (hK : NoCross K) : Nonempty (S ≃ₜ sphere (0 : E3) 1) :=
  H9.C1 S K hK
theorem A1 (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) (C D : ℝ → E3) (hC : Continuous C) (hD : Continuous D)
    (pC : ∀ t, C (t + 1) = C t) (pD : ∀ t, D (t + 1) = D t) (mC : ∀ t, C t ∈ Ω ∧ g (C t) = c)
    (mD : ∀ t, D t ∈ Ω ∧ g (D t) = c) (h0 : C 0 = D 0)
    (hloc : ∃ ε > 0, ContDiffOn ℝ 1 C (Ioo (-ε) ε) ∧ ContDiffOn ℝ 1 D (Ioo (-ε) ε))
    (hind : LinearIndependent ℝ ![deriv C 0, deriv D 0])
    (hone : ∀ s t, C s = D t → (∃ n : ℤ, s = n) ∧ ∃ n : ℤ, t = n) : False :=
  H7.A1 Ω hΩ hctr g hg hproper c0 c hcc hc C D hC hD pC pD mC mD hloc hind hone h0
theorem A2 (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0)
    (brouwer : ∀ F : E3 → E3, Continuous F → (∃ R, ∀ x, R ≤ ‖x‖ → F x = x) → Function.Surjective F) :
    ConnectedSpace {x | x ∈ Ω ∧ g x = c} :=
  HA2.A2 Ω hΩ hctr g hg hproper c0 c hcc hc brouwer

theorem brouwer (F : E3 → E3) (hF : Continuous F) (h : ∃ R, ∀ x, R ≤ ‖x‖ → F x = x) : Function.Surjective F :=
  H7.brouwer F hF h
theorem E1 (P : MvPolynomial (Fin 3) ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hc : ContractibleSpace (OMA.S_mo_477961.region P U)) :
    ∃ (Ω : Set MF.E3) (g : MF.E3 → ℝ) (c0 : ℝ), IsOpen Ω ∧
      Nonempty (OMA.S_mo_477961.region P U ≃ₜ Ω) ∧ ContDiffOn ℝ 4 g Ω ∧
      (∀ r, IsCompact (Ω ∩ g ⁻¹' Set.Iic r)) ∧ (∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) :=
  H6b.E1 P U hU hc
end IF

namespace HE
open Set Topology Filter Metric MF

lemma nocross (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ)
    (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0)
    (Y : Sys {x | x ∈ Ω ∧ g x = c})
    (hY : ∀ i, ContDiffOn ℝ 1 (fun z => (Y.χ i z : E3)) box ∧
      ∀ z ∈ box, Function.Injective (fderiv ℝ (fun z => (Y.χ i z : E3)) z))
    (K : Cells {x | x ∈ Ω ∧ g x = c})
    (hK : ∀ e : K.O, ∃ i, ∃ s r ε : ℝ, (s = 1 ∨ s = -1) ∧ 0 < r ∧ 0 < ε ∧
      (∀ t, |t| < ε → (s * Real.exp (-t) / 2, (0:ℝ)) ∈ box ∧ (s / 2, r * t) ∈ box ∧
        K.ν e (0, t) = Y.χ i (s * Real.exp (-t) / 2, 0) ∧ K.ν e (t, 0) = Y.χ i (s / 2, r * t))) :
    NoCross K := by
  rintro e C D hC hD pC pD ⟨ε0, hε0, hloc⟩ hone
  obtain ⟨i, s, r, ε, hs, hr, hε, hf⟩ := hK e
  obtain ⟨hψ, hinj⟩ := hY i
  let ψ : ℝ × ℝ → E3 := fun z => (Y.χ i z : E3)
  let γ : ℝ → ℝ × ℝ := fun t => (s * Real.exp (-t) / 2, 0)
  let η : ℝ → ℝ × ℝ := fun t => (s / 2, r * t)
  let C' : ℝ → E3 := fun t => (C t : E3)
  let D' : ℝ → E3 := fun t => (D t : E3)
  have hbox : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε0 ∧ δ ≤ ε :=
    ⟨min ε0 ε, lt_min hε0 hε, min_le_left _ _, min_le_right _ _⟩
  have hCeq : ∀ t ∈ Ioo (-δ) δ, C' t = (ψ ∘ γ) t := fun t ht => by
    have h1 : |t| < δ := abs_lt.2 ht
    show (C t : E3) = (Y.χ i (s * Real.exp (-t) / 2, 0) : E3)
    rw [(hloc t (h1.trans_le hδ1)).1, (hf t (h1.trans_le hδ2)).2.2.1]
  have hDeq : ∀ t ∈ Ioo (-δ) δ, D' t = (ψ ∘ η) t := fun t ht => by
    have h1 : |t| < δ := abs_lt.2 ht
    show (D t : E3) = (Y.χ i (s / 2, r * t) : E3)
    rw [(hloc t (h1.trans_le hδ1)).2, (hf t (h1.trans_le hδ2)).2.2.2]
  have hγm : MapsTo γ (Ioo (-δ) δ) box := fun t ht => (hf t ((abs_lt.2 ht).trans_le hδ2)).1
  have hηm : MapsTo η (Ioo (-δ) δ) box := fun t ht => (hf t ((abs_lt.2 ht).trans_le hδ2)).2.1
  have hγc : ContDiff ℝ 1 γ := by fun_prop
  have hηc : ContDiff ℝ 1 η := by fun_prop
  have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hnh : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h00
  have hγ0 : γ 0 = (s / 2, 0) := by simp [γ]
  have hη0 : η 0 = (s / 2, 0) := by simp [η]
  have hpb : ((s / 2, 0) : ℝ × ℝ) ∈ box := hγ0 ▸ hγm h00
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (s / 2, 0)) (s / 2, 0) :=
    ((hψ.contDiffAt (hbox.mem_nhds hpb)).differentiableAt one_ne_zero).hasFDerivAt
  have hγd : HasDerivAt γ (-(s / 2), 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s * Real.exp (-t) / 2) (-(s / 2)) 0 := by
      have h2 := (((Real.hasDerivAt_exp (-(0:ℝ))).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))).const_mul s).div_const 2
      have h3 : s * (Real.exp (-(0:ℝ)) * -1) / 2 = -(s / 2) := by
        rw [neg_zero, Real.exp_zero]
        ring
      rw [h3] at h2
      exact h2
    exact h1.prodMk (hasDerivAt_const _ _)
  have hηd : HasDerivAt η (0, r) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r * t) r 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul r
    exact (hasDerivAt_const _ _).prodMk h1
  have hCd : HasDerivAt C' (fderiv ℝ ψ (s / 2, 0) (-(s / 2), 0)) 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hψd hγd hγ0.symm).congr_of_eventuallyEq
      (by filter_upwards [hnh] with t ht using hCeq t ht)
  have hDd : HasDerivAt D' (fderiv ℝ ψ (s / 2, 0) (0, r)) 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hψd hηd hη0.symm).congr_of_eventuallyEq
      (by filter_upwards [hnh] with t ht using hDeq t ht)
  refine IF.A1 Ω hΩ hctr g hg hproper c0 c hcc hc C' D'
    (continuous_subtype_val.comp hC) (continuous_subtype_val.comp hD)
    (fun t => congrArg Subtype.val (pC t)) (fun t => congrArg Subtype.val (pD t))
    (fun t => (C t).2) (fun t => (D t).2) ?_ ⟨δ, hδ, ?_, ?_⟩ ?_
    (fun s t h => hone s t (Subtype.ext h))
  · rw [hCeq 0 h00, hDeq 0 h00, Function.comp_apply, Function.comp_apply, hγ0, hη0]
  · exact (hψ.comp hγc.contDiffOn hγm).congr hCeq
  · exact (hψ.comp hηc.contDiffOn hηm).congr hDeq
  · rw [hCd.deriv, hDd.deriv, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have h1 := hinj _ hpb (hab.trans (map_zero _).symm)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero, mul_zero, add_zero, zero_add] at h2 h3
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd (by linarith : s = 0) hs0
    · exact (mul_eq_zero.1 h3).resolve_right hr.ne'

lemma collar_homeo (Ω : Set E3) (hΩ : IsOpen Ω) (g : E3 → ℝ) (hg : ContDiffOn ℝ 2 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 c : ℝ) (hcc : c0 < c)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0)
    (Φ : {x | x ∈ Ω ∧ g x = c} ≃ₜ sphere (0 : E3) 1) :
    ∃ a < c, ∃ e : {x : Ω // g x ∈ Ioo a (c + 1)} ≃ₜ sphere (0 : E3) 1 × Ioo a (c + 1),
      ∀ x, ((e x).2 : ℝ) = g x.1 := by
  obtain ⟨a, ha0, hac⟩ := exists_between hcc
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := H2.transport hΩ hg hproper ha0 hc
  have hgc : Continuous (fun x : Ω => g x) := continuousOn_iff_continuous_domRestrict.1 hg.continuousOn
  let F : {x : Ω // g x ∈ Ioo a (c + 1)} → {x | x ∈ Ω ∧ g x = c} :=
    fun x => ⟨G x.1 c, hG1 _ x.1.2 x.2.1.le c hac.le⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact hG4.comp_continuous (f := fun x : {x : Ω // g x ∈ Ioo a (c + 1)} => ((x.1 : E3), c))
      (by fun_prop) (fun x => ⟨x.1.2, x.2.1.le, hac.le⟩)
  have hy : ∀ y : {x | x ∈ Ω ∧ g x = c}, a ≤ g y := fun y => by rw [y.2.2]; exact hac.le
  let R : sphere (0 : E3) 1 × Ioo a (c + 1) → {x : Ω // g x ∈ Ioo a (c + 1)} :=
    fun p => ⟨⟨G (Φ.symm p.1) p.2, (hG1 _ (Φ.symm p.1).2.1 (hy _) p.2 p.2.2.1.le).1⟩, by
      show g (G (Φ.symm p.1) p.2) ∈ _
      rw [(hG1 _ (Φ.symm p.1).2.1 (hy _) p.2 p.2.2.1.le).2]
      exact p.2.2⟩
  have hR : Continuous R := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact hG4.comp_continuous
      (f := fun p : sphere (0 : E3) 1 × Ioo a (c + 1) => ((Φ.symm p.1 : E3), (p.2 : ℝ)))
      (by fun_prop) (fun p => ⟨(Φ.symm p.1).2.1, hy _, p.2.2.1.le⟩)
  refine ⟨a, hac, ⟨⟨fun x => (Φ (F x), ⟨g x.1, x.2⟩), R, ?_, ?_⟩, ?_, hR⟩, fun x => rfl⟩
  · intro x
    refine Subtype.ext (Subtype.ext ?_)
    show G (Φ.symm (Φ (F x)) : E3) (g x.1) = x.1
    rw [Φ.symm_apply_apply]
    show G (G x.1 c) (g x.1) = x.1
    rw [hG3 _ x.1.2 x.2.1.le c hac.le _ x.2.1.le, hG2 _ x.1.2 x.2.1.le]
  · rintro ⟨y, t⟩
    have h1 := (Φ.symm y).2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show Φ (F (R (y, t))) = y
      rw [← Φ.eq_symm_apply]
      refine Subtype.ext ?_
      show G (G (Φ.symm y) t) c = Φ.symm y
      rw [hG3 _ h1.1 (hy _) t t.2.1.le c hac.le]
      have h2 := hG2 _ h1.1 (hy _)
      rwa [h1.2] at h2
    · exact (hG1 _ h1.1 (hy _) t t.2.1.le).2
  · exact (Φ.continuous.comp hF).prodMk
      (Continuous.subtype_mk (hgc.comp continuous_subtype_val) _)

lemma omega_E3 (Ω : Set E3) (hΩ : IsOpen Ω) (hctr : ContractibleSpace Ω) (g : E3 → ℝ)
    (hg : ContDiffOn ℝ 4 g Ω)
    (hproper : ∀ r, IsCompact (Ω ∩ g ⁻¹' Iic r)) (c0 : ℝ)
    (hc : ∀ x ∈ Ω, c0 ≤ g x → fderiv ℝ g x ≠ 0) : Nonempty (Ω ≃ₜ E3) := by
  obtain ⟨c, hcc, u, hu, ⟨L⟩⟩ := IF.B1 Ω hΩ g hg hproper c0 hc
  have hg2 : ContDiffOn ℝ 2 g Ω := hg.of_le (by norm_num)
  have hcpt : IsCompact {x | x ∈ Ω ∧ g x = c} := by
    have h1 := (hg.continuousOn.mono (inter_subset_left (t := g ⁻¹' Iic c))).preimage_isClosed_of_isClosed
      (hproper c).isClosed (isClosed_singleton (x := c))
    refine (hproper c).of_isClosed_subset ?_ (fun x hx => ⟨hx.1, hx.2.le⟩)
    have h2 : {x | x ∈ Ω ∧ g x = c} = Ω ∩ g ⁻¹' Iic c ∩ g ⁻¹' {c} := Set.ext fun x =>
      ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h2]
    exact h1
  have hreg : ∀ x ∈ Ω, g x = c → fderiv ℝ g x ≠ 0 := fun x hx h => hc x hx (h ▸ hcc.le)
  obtain ⟨Y, hY⟩ := IF.B2 Ω hΩ g hg c hcpt hreg u hu L
  have i1 : CompactSpace {x | x ∈ Ω ∧ g x = c} := isCompact_iff_compactSpace.1 hcpt
  have i2 : ConnectedSpace {x | x ∈ Ω ∧ g x = c} :=
    IF.A2 Ω hΩ hctr g hg hproper c0 c hcc hc IF.brouwer
  obtain ⟨K, hK⟩ := IF.C2 _ Y
  obtain ⟨Φ⟩ := IF.C1 _ K (nocross Ω hΩ hctr g hg hproper c0 c hcc hc Y hY K hK)
  obtain ⟨a, hac, e, he⟩ := collar_homeo Ω hΩ g hg2 hproper c0 c hcc hc Φ
  have hgc : Continuous (fun x : Ω => g x) := continuousOn_iff_continuous_domRestrict.1 hg.continuousOn
  have hcp : ∀ t, t < c + 1 → IsCompact {x : Ω | g x ≤ t} := fun t _ => by
    have h1 : IsCompact ((Subtype.val : Ω → E3) ⁻¹' (Ω ∩ g ⁻¹' Iic t)) :=
      IsInducing.subtypeVal.isCompact_preimage' (hproper t)
      (by rw [Subtype.range_coe]; exact inter_subset_left)
    have h2 : {x : Ω | g x ≤ t} = Subtype.val ⁻¹' (Ω ∩ g ⁻¹' Iic t) := Set.ext fun x =>
      ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
    rw [h2]
    exact h1
  have s0 : sphere (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨e1⟩ := H3.schoenflies_sublevel s0 hΩ.isOpenEmbedding_subtypeVal hgc hac
    (lt_add_one c) hcp e he
  obtain ⟨e2⟩ := H2.collar Ω hΩ g hg2 hproper c (fun x hx h => hc x hx (hcc.le.trans h))
  let e3 : ↥(Ω ∩ g ⁻¹' Iio c) ≃ₜ {x : Ω | g x < c} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(e2.trans e3).trans e1.symm⟩

lemma region_E3 (P : MvPolynomial (Fin 3) ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hc : ContractibleSpace (OMA.S_mo_477961.region P U)) :
    Nonempty (OMA.S_mo_477961.region P U ≃ₜ E3) := by
  obtain ⟨Ω, g, c0, hΩ, ⟨φ⟩, hg, hproper, hcr⟩ := IF.E1 P U hU hc
  obtain ⟨e⟩ := omega_E3 Ω hΩ φ.symm.contractibleSpace g hg hproper c0 hcr
  exact ⟨φ.trans e⟩

theorem main_neg : ¬ (type_of% @OMA.S_mo_477961.main) := by
  rintro ⟨H, G, U, V, hU, hV, h1, h2, h3⟩
  obtain ⟨e1⟩ := region_E3 H U hU h1
  obtain ⟨e2⟩ := region_E3 G V hV h2
  exact h3 ⟨e1.trans e2.symm⟩

end HE

open OMA.S_mo_477961 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477961.main) := HE.main_neg
