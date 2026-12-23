import OMAReductions.R_arxiv_2610_12078_R1
import Mathlib

-- Credit: @longvvy

open Algebra Module KaehlerDifferential MvPolynomial
open scoped TensorProduct nonZeroDivisors

namespace ConeDimension

/- Incomparability contracts strict prime chains, and going up lifts them. -/
private theorem integral_dim (B A : Type) [CommRing B] [CommRing A] [Algebra B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] : ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
    intro p q hpq
    exact Ideal.IsIntegral.comap_lt_comap (R := B) (I := p.asIdeal) (J := q.asIdeal) hpq
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP, hL⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver l.head.asIdeal A))
    obtain ⟨L, hlen, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L

/- After Noether normalization, the fraction field is finite separable over a
   rational function field. The differentials of the variables therefore remain a basis. -/
set_option maxHeartbeats 800000 in
private theorem normalized (n : ℕ) (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra (MvPolynomial (Fin n) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]
    [Module.IsTorsionFree (MvPolynomial (Fin n) ℂ) A]
    [Module.Finite (MvPolynomial (Fin n) ℂ) A] :
    ringKrullDim A = (finrank (FractionRing A) Ω[FractionRing A⁄ℂ] : WithBot ℕ∞) := by
  let B := MvPolynomial (Fin n) ℂ
  let K := FractionRing A
  let := FractionRing.liftAlgebra B K
  have : Algebra.FormallyEtale B (FractionRing B) :=
    Algebra.FormallyEtale.of_isLocalization B⁰
  have : Algebra.FormallyEtale (FractionRing B) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.comp B (FractionRing B) K
  have : IsScalarTower ℂ B K := IsScalarTower.to₁₂₄ ℂ B A K
  let b := ((mvPolynomialBasis ℂ (Fin n)).baseChange K).map
    (tensorKaehlerEquivOfFormallyEtale ℂ B K)
  rw [integral_dim B A, finrank_eq_card_basis b]
  simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]

private theorem affine_dim (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] :
    ringKrullDim A = (finrank (FractionRing A) Ω[FractionRing A⁄ℂ] : WithBot ℕ∞) := by
  obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let := g.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.IsTorsionFree (MvPolynomial (Fin n) ℂ) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Finite (MvPolynomial (Fin n) ℂ) A := hfin
  exact normalized n A

/- Right exactness identifies the relations after extending scalars. -/
private theorem tensor_ker {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (K : Type) [Field K] [Algebra A K] (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    LinearMap.ker (f.baseChange K) =
      Submodule.span K (Set.range fun x : LinearMap.ker f => (1 : K) ⊗ₜ[A] (x : M)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z, rfl⟩ := (lTensor_exact K (LinearMap.exact_subtype_ker_map f) hf x).mp hx
    clear hx
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a b =>
      change a ⊗ₜ[A] (b : M) ∈ _
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem (Submodule.span K (Set.range fun x : LinearMap.ker f =>
          (1 : K) ⊗ₜ[A] (x : M))) a (Submodule.subset_span (Set.mem_range_self b))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    simp [LinearMap.mem_ker.mp x.property]

/- In the basis of coordinate differentials, the conormal sequence gives
   precisely the gradient rows as relations, even after passage to the fraction field. -/
set_option maxHeartbeats 800000 in
private theorem jac_dim {n : ℕ} (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra (MvPolynomial (Fin n) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]
    (hs : Function.Surjective (algebraMap (MvPolynomial (Fin n) ℂ) A))
    (K : Type) [Field K] [Algebra A K] [Algebra ℂ K] [IsScalarTower ℂ A K]
    [Algebra.FormallyEtale A K] :
    finrank K Ω[K⁄ℂ] + finrank K (Submodule.span K
      (Set.range fun x : RingHom.ker (algebraMap (MvPolynomial (Fin n) ℂ) A) =>
        fun i => algebraMap A K (algebraMap (MvPolynomial (Fin n) ℂ) A (pderiv i x.val)))) = n := by
  let R := MvPolynomial (Fin n) ℂ
  let f := mapBaseChange ℂ R A
  have hf : Function.Surjective f := mapBaseChange_surjective ℂ R A hs
  let b := ((mvPolynomialBasis ℂ (Fin n)).baseChange A).baseChange K
  let e := b.equivFun
  let := Module.Finite.of_basis b
  have h := (f.baseChange K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective K hf),
    finrank_top, (tensorKaehlerEquivOfFormallyEtale ℂ A K).finrank_eq,
    finrank_eq_card_basis b, Fintype.card_fin,
    (e.submoduleMap _).finrank_eq, tensor_ker K f hf, Submodule.map_span] at h
  have coord (x : RingHom.ker (algebraMap R A)) :
      e ((1 : K) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] D ℂ R x.val)) =
        fun i => algebraMap A K (algebraMap R A (pderiv i x.val)) := by
    ext i
    simp only [e, b, R, Basis.equivFun_apply, Basis.baseChange_repr_tmul,
      mvPolynomialBasis_repr_apply, Algebra.smul_def, mul_one]
  have hex := exact_kerCotangentToTensor_mapBaseChange ℂ R A hs
  have eq : (⇑e.toLinearMap) '' (Set.range fun x : LinearMap.ker f =>
      (1 : K) ⊗ₜ[A] (x : A ⊗[R] Ω[R⁄ℂ])) =
      Set.range (fun x : RingHom.ker (algebraMap R A) =>
        fun i => algebraMap A K (algebraMap R A (pderiv i x.val))) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ := (hex x.val).mp x.property
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ t
      dsimp only
      rw [← ht, kerCotangentToTensor_toCotangent]
      exact ⟨y, (coord y).symm⟩
    · rintro ⟨x, rfl⟩
      have hx : (1 : A) ⊗ₜ[R] D ℂ R x.val ∈ LinearMap.ker f :=
        (hex _).mpr ⟨Ideal.toCotangent _ x, kerCotangentToTensor_toCotangent _ _ _ _⟩
      exact ⟨_, ⟨⟨_, hx⟩, rfl⟩, coord x⟩
  rw [eq] at h
  exact h

/- Choose independent rows and then independent columns. Their determinant
   witnesses the same lower bound on rank under any specialization where it survives. -/
set_option maxHeartbeats 800000 in
private theorem minor {R ι : Type} [CommRing R] {n : ℕ} (v : ι → Fin n → R)
    {K : Type} [Field K] (φ : R →+* K) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      finrank K (Submodule.span K (Set.range fun a i => φ (v a i))) ≤
      finrank L (Submodule.span L (Set.range fun a i => ψ (v a i))) := by
  classical
  let w : ι → Fin n → K := fun a i => φ (v a i)
  obtain ⟨s, r, _, hs, hr⟩ := exists_linearIndependent' K w
  have : Finite s := hr.finite
  let := Fintype.ofFinite s
  let M : Matrix s (Fin n) K := Matrix.of (w ∘ r)
  have hM : M.rank = Fintype.card s := LinearIndependent.rank_matrix (M := M) hr
  obtain ⟨t, c, _, ht, hc⟩ := exists_linearIndependent' K M.col
  have : Finite t := hc.finite
  let := Fintype.ofFinite t
  have he : Fintype.card s = Fintype.card t := by
    rw [← hM, Matrix.rank_eq_finrank_span_cols, ← ht, finrank_span_eq_card hc]
  let e := Fintype.equivOfCardEq he
  let D : Matrix s s R := Matrix.of fun i j => v (r i) (c (e j))
  refine ⟨D.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    have h : LinearIndependent K (φ.mapMatrix D).col := hc.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h)).ne_zero
  · intro L _ ψ hd
    rw [RingHom.map_det] at hd
    let N : Matrix s (Fin n) L := Matrix.of fun i j => ψ (v (r i) j)
    change finrank K (Submodule.span K (Set.range w)) ≤ _
    rw [← hs, finrank_span_eq_card hr]
    calc
      _ = (ψ.mapMatrix D).rank := (Matrix.rank_of_det_ne_zero hd).symm
      _ ≤ N.rank := N.rank_submatrix_le id (c ∘ e)
      _ ≤ _ := by
        rw [Matrix.rank_eq_finrank_span_row]
        exact Submodule.finrank_mono (Submodule.span_mono (by
          rintro _ ⟨a, rfl⟩
          exact ⟨r a, rfl⟩))

/- Multiplying the generic minor by a coordinate that survives modulo P
   ensures the Nullstellensatz produces a point away from the origin. -/
set_option maxHeartbeats 800000 in
private theorem rank_at_generic {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : P.IsPrime) (v : Fin n → ℂ) (hv : v ≠ 0)
    (hz : ∀ f ∈ P, eval v f = 0)
    (hs : ∀ w : Fin n → ℂ, w ≠ 0 → (∀ f ∈ P, eval w f = 0) →
      finrank ℂ (Submodule.span ℂ {g : Fin n → ℂ |
        ∃ f ∈ P, g = fun i => eval w (pderiv i f)}) = 2)
    {K : Type} [Field K] (φ : MvPolynomial (Fin n) ℂ →+* K)
    (hφ : ∀ f, φ f = 0 ↔ f ∈ P) :
    finrank K (Submodule.span K (Set.range fun f : P => fun i => φ (pderiv i f.val))) = 2 := by
  let u : P → Fin n → MvPolynomial (Fin n) ℂ := fun f i => pderiv i f.val
  have atPoint (w : Fin n → ℂ) (hw : w ≠ 0) (hw' : ∀ f ∈ P, eval w f = 0) :
      finrank ℂ (Submodule.span ℂ (Set.range fun f i => eval w (u f i))) = 2 := by
    have hset : (Set.range fun f i => eval w (u f i)) =
        {g : Fin n → ℂ | ∃ f ∈ P, g = fun i => eval w (pderiv i f)} := by
      ext g
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨_, f.property, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨⟨f, hf⟩, rfl⟩
    rw [hset, hs w hw hw']
  apply le_antisymm
  · obtain ⟨d, hd, hm⟩ := minor u φ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hX : X i ∉ P := fun h => hi (by simpa using hz _ h)
    have hprod : X i * d ∉ P := fun h =>
      (hp.mem_or_mem h).elim hX (fun h' => hd ((hφ d).mpr h'))
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
      mem_vanishingIdeal_iff] at hprod
    push Not at hprod
    obtain ⟨w, hw, hn⟩ := hprod
    change eval w (X i * d) ≠ 0 at hn
    rw [map_mul, eval_X] at hn
    have hw0 : w ≠ 0 := by rintro rfl; exact hn (zero_mul _)
    rw [← atPoint w hw0 hw]
    exact hm ℂ (eval w) (right_ne_zero_of_mul hn)
  · obtain ⟨d, hd, hm⟩ := minor u (eval v)
    rw [← atPoint v hv hz]
    exact hm K φ (fun h => hd (hz d ((hφ d).mp h)))

end ConeDimension

open ConeDimension

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_arxiv_2610_12078_R1.H1 := by
  intro P hp _ hs
  rintro ⟨v, hv, hz⟩
  let R := MvPolynomial (Fin (5 + 1)) ℂ
  let A := R ⧸ P
  let K := FractionRing A
  let φ := (algebraMap A K).comp (algebraMap R A)
  have hφ (f : R) : φ f = 0 ↔ f ∈ P := by
    change algebraMap A K (Ideal.Quotient.mk P f) = 0 ↔ _
    rw [← map_zero (algebraMap A K), (IsFractionRing.injective A K).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hrg := rank_at_generic P hp v hv hz hs φ hφ
  have het : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization A⁰
  have h := jac_dim (n := 5 + 1) A Ideal.Quotient.mk_surjective K
  have hker : RingHom.ker (algebraMap R A) = P := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  change finrank K Ω[K⁄ℂ] + finrank K (Submodule.span K
    (Set.range fun f : RingHom.ker (algebraMap R A) => fun i => φ (pderiv i f.val))) = 5 + 1 at h
  rw [hker, hrg] at h
  have hdim : finrank K Ω[K⁄ℂ] = 4 := by omega
  rw [affine_dim A, hdim]
  norm_num
