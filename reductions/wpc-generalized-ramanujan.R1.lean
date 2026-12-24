import OMAStatements.S_wpc_generalized_ramanujan

-- Reduction wpc-generalized-ramanujan.R1 of Generalized Ramanujan for GL(n)
-- Credit: @perturbedmuffin

namespace OMA.R_wpc_generalized_ramanujan_R1

open NumberField IsDedekindDomain MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Topology

/-- Local spherical transfer from trace temperedness to a one-sided Satake bound. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
  ∀ (ω : (Adeles K)ˣ → ℂ) (v : HeightOneSpectrum (𝓞 K)),
    IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω →
    ∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
      ∀ c : ℕ → ℂ, IsSphericalHeckeEigenformAt φ v c →
        ∀ z : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c z = 0 → ‖z‖ ≤ 1

/-- A common infinite-place majorant for the compact-type traces, with countably many moments. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ v : InfinitePlace K,
  let F := v.Completion
  let E := infinitePlaceMatrix (n := n) v
  let Kmax := infiniteMaxCompact (n := n) v
  let slab := infiniteSlab (n := n) v
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
  ∃ w : Matrix (Fin n) (Fin n) F → ℝ, (∀ M, 0 ≤ w M ∧ w M ≤ 1) ∧
    (∀ k : ℕ, 0 < k → IntegrableOn (fun M => w M ^ (2 + (k : ℝ)⁻¹)) slab μ) ∧
  ∀ ω : (Adeles K)ˣ → ℂ,
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
    AEStronglyMeasurable (fun M => ‖(Φ M).trace‖) (μ.restrict slab) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ M ∂μ.restrict slab, ‖(Φ M).trace‖ ≤ C * w M

/-- A common finite-place majorant for the compact-type traces, with countably many moments. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ v : HeightOneSpectrum (𝓞 K),
  let F := (v.adicCompletion K)
  let E := finitePlaceMatrix (n := n) v
  let Kmax := finiteMaxCompact (n := n) v
  let slab := finiteSlab (n := n) v
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
  ∃ w : Matrix (Fin n) (Fin n) F → ℝ, (∀ M, 0 ≤ w M ∧ w M ≤ 1) ∧
    (∀ k : ℕ, 0 < k → IntegrableOn (fun M => w M ^ (2 + (k : ℝ)⁻¹)) slab μ) ∧
  ∀ ω : (Adeles K)ˣ → ℂ,
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
    AEStronglyMeasurable (fun M => ‖(Φ M).trace‖) (μ.restrict slab) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ M ∂μ.restrict slab, ‖(Φ M).trace‖ ≤ C * w M

open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan

theorem hecke_endpoint_normalization {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ) (c : ℕ → ℂ)
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    (hzero : IsHeckeCosetReps (n := n) v 0 {1})
    (hcentral : ∃ z : (Adeles K)ˣ, IsHeckeCosetReps v n
      {Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z}) :
    c 0 = 1 ∧ ‖c n‖ = 1 := by
  classical
  obtain ⟨⟨g, hg⟩, _, _, _, hunit, hchar, _, _⟩ := hcusp
  obtain ⟨z, hz⟩ := hcentral
  let s := Matrix.GeneralLinearGroup.scalar (Fin n) z
  have h0 : φ g = c 0 * φ g := by
    simpa only [Finset.sum_singleton, mul_one] using heigen.2 0 (Nat.zero_le n) {1} hzero g
  have hn : φ (g * s) = c n * φ g := by
    simpa only [Finset.sum_singleton] using heigen.2 n (le_refl n) {s} hz g
  have hchar' : φ (g*s) = ω z * φ g := by
    rw [show g*s = s*g from (Matrix.GeneralLinearGroup.scalar_commute z g).symm]
    exact hchar z g
  have hcn : c n = ω z := mul_right_cancel₀ hg (hn.symm.trans hchar')
  exact ⟨mul_right_cancel₀ hg (h0.symm.trans (one_mul _).symm), hcn ▸ hunit z⟩

open Polynomial OMA.S_wpc_generalized_ramanujan

private theorem prod_norm_le_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    simpa using mul_le_mul (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))
      (norm_nonneg s.prod) (by norm_num : (0 : ℝ) ≤ 1)

theorem unit_roots (P : ℂ[X]) (hm : P.Monic) (hc : ‖P.coeff 0‖ = 1)
    (hb : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) (z : ℂ) (hz : P.eval z = 0) : ‖z‖ = 1 := by
  have hprod := congrArg (fun w : ℂ => ‖w‖) ((IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc] at hprod
  have hzin := (Polynomial.mem_roots hm.ne_zero).mpr hz
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hzin
  rw [hs, Multiset.prod_cons, norm_mul] at hprod
  have hle : ‖s.prod‖ ≤ 1 := by
    apply prod_norm_le_one
    intro w hw
    apply hb
    apply (Polynomial.mem_roots hm.ne_zero).mp
    rw [hs]
    exact Multiset.mem_cons_of_mem hw
  apply le_antisymm (hb z hz)
  calc 1 = ‖z‖ * ‖s.prod‖ := hprod
       _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
       _ = ‖z‖ := mul_one _

theorem satake_unit_of_upper (n q : ℕ) (c : ℕ → ℂ) (hzero : c 0 = 1) (hdet : ‖c n‖ = 1)
    (hupper : ∀ z : ℂ, satakePolynomialEval n q c z = 0 → ‖z‖ ≤ 1) :
    ∀ z : ℂ, satakePolynomialEval n q c z = 0 → ‖z‖ = 1 := by
  classical
  let a (k : ℕ) : ℂ := (-1 : ℂ)^k * c k / (Real.sqrt q : ℂ)^(k*(n-k))
  let P : ℂ[X] := ∑ k ∈ Finset.range (n+1), Polynomial.monomial (n-k) (a k)
  have heval (z : ℂ) : P.eval z = satakePolynomialEval n q c z := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, a, satakePolynomialEval]
  have hcoeff (j : ℕ) (hj : j ≤ n) : P.coeff (n-j) = a j := by
    change (∑ k ∈ Finset.range (n+1), Polynomial.monomial (n-k) (a k)).coeff (n-j) = a j
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      apply Polynomial.coeff_monomial_of_ne
      have := Finset.mem_range.mp hk
      omega
    · simp [Finset.mem_range, hj]
  have hmonic : P.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)
    · simpa [a, hzero] using hcoeff 0 (Nat.zero_le n)
  have hconst : ‖P.coeff 0‖ = 1 := by
    have h := hcoeff n (le_refl n)
    simpa [Nat.sub_self, a, norm_mul, norm_pow, hdet] using congrArg (fun z : ℂ => ‖z‖) h
  intro z hz
  exact unit_roots P hmonic hconst (fun w hw => hupper w ((heval w).symm.trans hw)) z ((heval z).trans hz)


lemma integrable_of_envelope_samples {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {g w : α → ℝ} (hg : AEStronglyMeasurable g (μ.restrict s))
    (hgn : ∀ x, 0 ≤ g x) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : ∀ k : ℕ, 0 < k → IntegrableOn (fun x => w x ^ (2 + (k : ℝ)⁻¹)) s μ)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ.restrict s, g x ≤ C * w x)
    {ε : ℝ} (he : 0 < ε) : IntegrableOn (fun x => g x ^ (2 + ε)) s μ := by
  obtain ⟨C, hCpos, hbound⟩ := hC
  obtain ⟨k, hk, hke⟩ := Real.exists_nat_pos_inv_lt he
  have hq : 0 ≤ 2 + ε := by linarith
  have hs : 0 ≤ 2 + (k : ℝ)⁻¹ := by positivity
  have hdom := (hm k hk).const_mul (C ^ (2 + ε))
  apply hdom.mono' ((hg.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hgn x) _)]
  calc
    g x ^ (2 + ε) ≤ (C * w x) ^ (2 + ε) := Real.rpow_le_rpow (hgn x) hx hq
    _ = C ^ (2 + ε) * w x ^ (2 + ε) := Real.mul_rpow hCpos.le (hw x).1
    _ ≤ C ^ (2 + ε) * w x ^ (2 + (k : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hCpos.le _)
      exact Real.rpow_le_rpow_of_exponent_ge' (hw x).1 (hw x).2 hs (by linarith)

lemma supported_uniformizer_scalar {K : Type} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (z : (Adeles K)ˣ) (t : v.adicCompletion K), Valued.v t = WithZero.exp (-1 : ℤ) ∧
      IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z) ∧
      localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) t ∧
      IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) ∧
      localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) t⁻¹ := by
  classical
  let A := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletionIntegers K
  let em : v.adicCompletion K →* Adeles K :=
    { toFun := fun x => (1, RestrictedProduct.mulSingle A v x)
      map_one' := by
        apply Prod.ext
        · rfl
        · exact RestrictedProduct.mulSingle_one A v
      map_mul' := fun x y => by
        apply Prod.ext
        · exact (one_mul (1 : InfiniteAdeleRing K)).symm
        · exact RestrictedProduct.mulSingle_mul A v x y }
  have e1 (x) : (em x).1 = 1 := rfl
  have e2 (x) : (em x).2 = RestrictedProduct.mulSingle A v x := rfl
  have z1 : (0 : Adeles K).1 = 0 := rfl
  have z2 (w : HeightOneSpectrum (𝓞 K)) : (0 : Adeles K).2 w = 0 := rfl
  have hs (u : (v.adicCompletion K)ˣ) :
      IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map em u)) ∧
      localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map em u)) =
        Matrix.scalar (Fin n) (u : v.adicCompletion K) := by
    constructor
    · constructor
      · intro i j
        change ((Matrix.scalar (Fin n) (em u)) i j).1 = _
        by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply,h,e1,z1]
      · intro w hw
        apply Matrix.ext
        intro i j
        change ((Matrix.scalar (Fin n) (em u)) i j).2 w = _
        by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply,h,e2,z2]
        exact RestrictedProduct.mulSingle_eq_of_ne A _ hw
    · apply Matrix.ext
      intro i j
      change ((Matrix.scalar (Fin n) (em u)) i j).2 v = _
      by_cases h : i = j <;> simp [Matrix.scalar_apply, h,e2,z2]
      exact RestrictedProduct.mulSingle_eq_same A _ _
  obtain ⟨t, ht⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  have ht0 : t ≠ 0 := (Valuation.ne_zero_iff _).mp (ht.trans_ne WithZero.coe_ne_zero)
  let u := Units.mk0 t ht0
  refine ⟨Units.map em u, t, ht, (hs u).1, (hs u).2, ?_, ?_⟩
  · simpa using (hs u⁻¹).1
  · simpa [u] using (hs u⁻¹).2

lemma valuation_adjugate_entries {F Γ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] [DecidableEq ι] (v : Valuation F Γ) (A : Matrix ι ι F)
    (h : ∀ i j, v (A i j) ≤ 1) (i j : ι) : v (A.adjugate i j) ≤ 1 := by
  let B : Matrix ι ι v.integer := fun x y => ⟨A x y, h x y⟩
  have hm : v.integer.subtype.mapMatrix B = A := rfl
  have he := congrArg (fun M : Matrix ι ι F => M i j) (v.integer.subtype.map_adjugate B)
  rw [hm] at he
  change (B.adjugate i j : F) = A.adjugate i j at he
  rw [← he]
  exact (B.adjugate i j).property

lemma valuation_inverse_entries {F Γ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] [DecidableEq ι] (v : Valuation F Γ) (A : Matrix ι ι F)
    (h : ∀ i j, v (A i j) ≤ 1) (hd : v A.det = 1) (i j : ι) : v (A⁻¹ i j) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  change v (A.det⁻¹ * A.adjugate i j) ≤ 1
  rw [map_mul, map_inv₀, hd, inv_one, one_mul]
  exact valuation_adjugate_entries v A h i j

theorem scaled_hecke_integral {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (u : v.adicCompletion K)
    (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hA : ∀ i j, Valued.v ((A⁻¹) i j) ≤ WithZero.exp (1 : ℤ))
    (hd : Valued.v A.det = WithZero.exp (-(n : ℤ))) :
    ∀ i j, Valued.v (u⁻¹ * A i j) ≤ 1 := by
  classical
  have hu' : u ≠ 0 := by
    intro h
    exact WithZero.exp_ne_zero (hu.symm.trans (by simp [h]))
  have hd' : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact WithZero.exp_ne_zero (hd.symm.trans (by simp [h]))
  let := invertibleOfNonzero hu'
  have hdetinv : IsUnit (A⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hd'.inv
  have hB (i j : Fin n) : Valued.v ((u • A⁻¹) i j) ≤ 1 := by
    change Valued.v (u * (A⁻¹) i j) ≤ 1
    rw [map_mul, hu]
    calc
      _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := by simpa only [mul_comm] using mul_le_mul_left (hA i j) (WithZero.exp (-1 : ℤ))
      _ = 1 := by rw [← WithZero.exp_add]; norm_num
  have hexp : WithZero.exp (-1 : ℤ) ^ n = WithZero.exp (-(n : ℤ)) := by
    rw [← WithZero.exp_nsmul]
    simp
  have hdetB : Valued.v (u • A⁻¹).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      map_mul, map_pow, map_inv₀, hu, hd, hexp]
    simp
  intro i j
  have h := valuation_inverse_entries Valued.v (u • A⁻¹) hB hdetB i j
  rw [Matrix.inv_smul _ _ hdetinv, invOf_eq_inv, Matrix.nonsing_inv_nonsing_inv _ hd'] at h
  exact h

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem local_gl_hom (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : GLA K n →* Matrix.GeneralLinearGroup (Fin n) (v.adicCompletion K),
      ∀ g, (f g).val = localMatrix v g := by
  let f : Adeles K →+* v.adicCompletion K := {
    toFun := fun a => a.2 v
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_one' := rfl }
  exact ⟨Matrix.GeneralLinearGroup.map f, fun _ => rfl⟩

private theorem loc_mul (v : HeightOneSpectrum (𝓞 K)) (g h : GLA K n) :
    localMatrix v (g*h) = localMatrix v g * localMatrix v h := by
  obtain ⟨f, hf⟩ := local_gl_hom (n := n) v
  rw [← hf, ← hf, ← hf, map_mul]
  rfl

private theorem loc_inv (v : HeightOneSpectrum (𝓞 K)) (g : GLA K n) :
    localMatrix v g⁻¹ = (localMatrix v g)⁻¹ := by
  obtain ⟨f, hf⟩ := local_gl_hom (n := n) v
  rw [← hf, ← hf, map_inv, Matrix.GeneralLinearGroup.coe_inv]

private theorem supported_quotient (v : HeightOneSpectrum (𝓞 K)) {s h : GLA K n}
    (hs : IsSupportedAt v s) (hh : IsSupportedAt v h) : IsSupportedAt v (s⁻¹*h) := by
  classical
  let f : Adeles K →+* InfiniteAdeleRing K := {
    toFun := fun x => x.1
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_one' := rfl }
  let G : GLA K n →* Matrix.GeneralLinearGroup (Fin n) (InfiniteAdeleRing K) :=
    Matrix.GeneralLinearGroup.map f
  have arch1 (g : GLA K n) (hg : IsSupportedAt v g) : G g = 1 := by
    apply Units.ext
    ext i j
    exact hg.1 i j
  constructor
  · have he : G (s⁻¹*h) = 1 := by
      rw [map_mul, map_inv, arch1 s hs, arch1 h hh, inv_one, one_mul]
    intro i j
    exact congrArg (fun k : Matrix.GeneralLinearGroup (Fin n) (InfiniteAdeleRing K) => k.val i j) he
  · intro w hw
    rw [loc_mul, loc_inv, hs.2 w hw, hh.2 w hw, inv_one, one_mul]

theorem top_coset_of_uniformizer (v : HeightOneSpectrum (𝓞 K)) (u : v.adicCompletion K)
    (s : GLA K n) (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (hsupp : IsSupportedAt v s)
    (hloc : localMatrix v s = Matrix.scalar (Fin n) u)
    (hintegral : ∀ A : Matrix (Fin n) (Fin n) (v.adicCompletion K),
      (∀ i j, Valued.v ((A⁻¹) i j) ≤ WithZero.exp (1 : ℤ)) →
      Valued.v A.det = WithZero.exp (-(n : ℤ)) → ∀ i j, Valued.v (u⁻¹*A i j) ≤ 1) :
    IsHeckeCosetReps v n {s} := by
  classical
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  have hsc : localMatrix v s = u • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [hloc]
    ext i j
    by_cases he : i = j <;> simp [Matrix.scalar_apply, he]
  have hsinv : localMatrix v s⁻¹ = u⁻¹ • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [loc_inv, hsc]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hu0, one_smul, one_mul]
  have hvar : (Valued.v u)⁻¹ = WithZero.exp (1 : ℤ) := by rw [hu]; simp
  constructor
  · intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    refine ⟨hsupp, ?_, ?_, ?_⟩
    · intro i j
      rw [hsc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs with he
      · rw [mul_one, hu, ← WithZero.exp_zero (M := ℤ)]
        exact WithZero.exp_le_exp.mpr (by decide)
      · simp
    · intro i j
      rw [hsinv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases he : i = j <;> simp [he, map_inv₀, hvar]
    · rw [hsc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow, hu,
        ← WithZero.exp_nsmul]
      simp
  · intro g hg
    obtain ⟨hgsupp, _, hginv, hgdet⟩ := hg
    have ha := hintegral (localMatrix v g) (by simpa only [loc_inv] using hginv) hgdet
    refine ⟨s, ⟨Finset.mem_singleton_self _, supported_quotient v hsupp hgsupp, ?_, ?_⟩,
      fun r hr => Finset.mem_singleton.mp hr.1⟩
    · intro i j
      rw [loc_mul, hsinv, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
      exact ha i j
    · intro i j
      rw [mul_inv_rev, inv_inv, loc_mul, hsc, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
      change Valued.v (u * localMatrix v g⁻¹ i j) ≤ 1
      rw [map_mul]
      calc Valued.v u * Valued.v (localMatrix v g⁻¹ i j) ≤ Valued.v u * (Valued.v u)⁻¹ :=
             by gcongr; exact (hginv i j).trans_eq hvar.symm
           _ = 1 := mul_inv_cancel₀ (by rw [hu]; exact WithZero.exp_ne_zero)

theorem coset_zero (v : HeightOneSpectrum (𝓞 K)) : IsHeckeCosetReps (n := n) v 0 {1} := by
  classical
  have hl (w : HeightOneSpectrum (𝓞 K)) : localMatrix w (1 : GLA K n) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [localMatrix, Matrix.one_apply, h] <;> rfl
  have hs : IsSupportedAt v (1 : GLA K n) := by
    refine ⟨?_, fun w _ => hl w⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
  have hle (i j : Fin n) : Valued.v (localMatrix v (1 : GLA K n) i j) ≤ 1 := by
    rw [hl]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hexp : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (1 : ℤ) := by
    simpa using (WithZero.exp_le_exp.mpr (by decide : (0 : ℤ) ≤ 1))
  constructor
  · intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    refine ⟨hs, hle, ?_, ?_⟩
    · intro i j
      simpa only [inv_one] using (hle i j).trans hexp
    · simp [hl]
  · intro g hg
    obtain ⟨hsup, hgr, _, hdet⟩ := hg
    have hinv (i j : Fin n) : localMatrix v g⁻¹ i j ∈ v.adicCompletionIntegers K := by
      rw [loc_inv]
      exact valuation_inverse_entries Valued.v _ hgr (by simpa using hdet) i j
    refine ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩, fun r hr => Finset.mem_singleton.mp hr.1⟩
    simp only [inv_one, one_mul]
    exact ⟨hsup, hgr, hinv⟩

end

theorem satake_rank_one (q : ℕ) (c : ℕ → ℂ) (hc0 : c 0 = 1) (hc1 : ‖c 1‖ = 1)
    (z : ℂ) (hz : satakePolynomialEval 1 q c z = 0) : ‖z‖ = 1 := by
  have heq : z - c 1 = 0 := by
    simpa [satakePolynomialEval, Finset.sum_range_succ, hc0, sub_eq_add_neg] using hz
  simpa [sub_eq_zero.mp heq] using hc1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_generalized_ramanujan.main := by
  intro hspherical hinfinite hfinite K _ _ n hn ω
  have infiniteTempered (v : InfinitePlace K) : IsTemperedAt (n := n)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω := by
    letI : MeasurableSpace (Matrix (Fin n) (Fin n) v.Completion) := borel _
    intro d f hf hlin ρ hρ Φ hΦ μ hμ ε hε
    obtain ⟨w, hw, hm, hdom⟩ := hinfinite K n hn v μ hμ
    obtain ⟨hMeas, hBound⟩ := hdom ω d f hf hlin ρ hρ Φ hΦ
    exact integrable_of_envelope_samples hMeas (fun _ => norm_nonneg _) hw hm hBound hε
  have finiteTempered (v : HeightOneSpectrum (𝓞 K)) : IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω := by
    letI : MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := borel _
    intro d f hf hlin ρ hρ Φ hΦ μ hμ ε hε
    obtain ⟨w, hw, hm, hdom⟩ := hfinite K n hn v μ hμ
    obtain ⟨hMeas, hBound⟩ := hdom ω d f hf hlin ρ hρ Φ hΦ
    exact integrable_of_envelope_samples hMeas (fun _ => norm_nonneg _) hw hm hBound hε
  refine ⟨?_, infiniteTempered, finiteTempered⟩
  intro φ hφ v c hc
  obtain ⟨z, u, hu, hsupp, hloc, _⟩ := supported_uniformizer_scalar n v
  have hcentral := top_coset_of_uniformizer v u _ hu hsupp hloc
    (fun A => scaled_hecke_integral v u A hu)
  obtain ⟨hc0, hcn⟩ := hecke_endpoint_normalization v φ ω c hφ hc (coset_zero v) ⟨z, hcentral⟩
  by_cases h : n = 1
  · subst n
    exact satake_rank_one _ c hc0 hcn
  · exact satake_unit_of_upper n _ c hc0 hcn
      (hspherical K n (by omega) ω v (finiteTempered v) φ hφ c hc)

end OMA.R_wpc_generalized_ramanujan_R1
