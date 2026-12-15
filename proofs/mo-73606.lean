import OMAStatements.S_mo_73606

namespace OMA.P_mo_73606

open OMA.S_mo_73606

local instance instPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## Section 1: 5-adic norm bounds and quadratic extension `E5 = ℚ_[5](√5)` -/

private lemma norm_five_padic : ‖(5 : ℚ_[5])‖ = (1 / 5 : ℝ) := by
  have h5ne : (5 : ℚ_[5]) ≠ 0 := by norm_num
  have hval : (5 : ℚ_[5]).valuation = 1 := Padic.valuation_p (p := 5)
  rw [Padic.norm_eq_zpow_neg_valuation h5ne, hval]
  norm_num

private lemma padic_intCast_norm_le_one (z : ℤ) : ‖(z : ℚ_[5])‖ ≤ 1 := by
  simpa using (z : ℤ_[5]).prop

private lemma padic_norm_le_one_or_five_le (x : ℚ_[5]) : ‖x‖ ≤ 1 ∨ (5 : ℝ) ≤ ‖x‖ := by
  by_cases hx : x = 0
  · left; simp [hx]
  · rw [Padic.norm_eq_zpow_neg_valuation hx]
    by_cases hv : (-x.valuation : ℤ) ≤ 0
    · left
      have : (5 : ℝ) ^ (-x.valuation) ≤ (5 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hv
      simpa using this
    · right
      have hv1 : (1 : ℤ) ≤ -x.valuation := by omega
      have : (5 : ℝ) ^ (1 : ℤ) ≤ (5 : ℝ) ^ (-x.valuation) :=
        zpow_le_zpow_right₀ (by norm_num) hv1
      simpa using this

private lemma padic_norm_lt_five_iff (x : ℚ_[5]) : ‖x‖ < 5 ↔ ‖x‖ ≤ 1 := by
  rcases padic_norm_le_one_or_five_le x with h | h <;> constructor <;> intro _ <;> linarith

private lemma isOpen_padicUnitBall : IsOpen {x : ℚ_[5] | ‖x‖ ≤ 1} := by
  have hset : {x : ℚ_[5] | ‖x‖ ≤ 1} = Metric.ball (0 : ℚ_[5]) 5 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right, padic_norm_lt_five_iff]
  rw [hset]
  exact Metric.isOpen_ball

private lemma isCompact_padicUnitBall : IsCompact {x : ℚ_[5] | ‖x‖ ≤ 1} := by
  have himg : (Subtype.val : ℤ_[5] → ℚ_[5]) '' Set.univ = {x : ℚ_[5] | ‖x‖ ≤ 1} := by
    ext x
    refine ⟨fun ⟨z, _, hz⟩ => hz ▸ z.prop, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ : IsCompact (Set.univ : Set ℤ_[5])).image continuous_subtype_val

private noncomputable def f5 : Polynomial ℚ_[5] := Polynomial.X ^ 2 - Polynomial.C 5

private lemma f5_monic : f5.Monic :=
  Polynomial.monic_X_pow_sub_C (5 : ℚ_[5]) (by decide)

private lemma f5_natDegree : f5.natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

private lemma f5_ne_zero : f5 ≠ 0 := f5_monic.ne_zero

private lemma f5_irred : Irreducible f5 := by
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hunit
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [f5_natDegree] at this
    omega
  · have ha : a ≠ 0 := fun h => f5_ne_zero (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => f5_ne_zero (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, f5_natDegree]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc
      apply ha
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero]
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc
        apply hb
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_eq := Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        have hc1 : a.coeff 1 ≠ 0 := by
          have hl : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
          rwa [Polynomial.leadingCoeff, ha1] at hl
        let r : ℚ_[5] := -a.coeff 0 / a.coeff 1
        have haroot : a.eval r = 0 := by
          conv_lhs => rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
          field_simp [hc1]
          ring
        have hfroot : f5.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, haroot, zero_mul]
        have hr2 : r ^ 2 = 5 := by
          simpa [f5, sub_eq_zero] using hfroot
        have hrne : r ≠ 0 := by
          intro h
          rw [h, zero_pow (by decide)] at hr2
          norm_num at hr2
        have hval := Padic.valuation_mul hrne hrne
        rw [← pow_two, hr2] at hval
        have hv5 : (5 : ℚ_[5]).valuation = 1 := Padic.valuation_p (p := 5)
        rw [hv5] at hval
        omega

private local instance instIrredF5 : Fact (Irreducible f5) := ⟨f5_irred⟩

private abbrev E5 : Type := AdjoinRoot f5

private noncomputable def pi5 : E5 := AdjoinRoot.root f5

private lemma pi5_sq : pi5 ^ 2 = (5 : E5) := by
  have h := AdjoinRoot.eval₂_root f5
  rw [f5, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  simp only [map_ofNat] at h
  exact sub_eq_zero.mp h

private lemma e5_natCast_ne_zero {k : ℕ} (hk : (k : ℚ_[5]) ≠ 0) : (k : E5) ≠ 0 := by
  have h : (k : E5) = algebraMap ℚ_[5] E5 (k : ℚ_[5]) := by simp
  rw [h]
  simpa only [map_zero] using (algebraMap ℚ_[5] E5).injective.ne hk

private lemma pi5_ne_zero : pi5 ≠ 0 := by
  intro h
  have h5 := pi5_sq
  rw [h, zero_pow (by decide)] at h5
  exact e5_natCast_ne_zero (by norm_num) h5.symm

private noncomputable def pb5 : PowerBasis ℚ_[5] E5 := AdjoinRoot.powerBasis f5_ne_zero

private lemma pb5_dim : pb5.dim = 2 := by
  rw [pb5, AdjoinRoot.powerBasis_dim, f5_natDegree]

private noncomputable def b5 : Module.Basis (Fin 2) ℚ_[5] E5 :=
  pb5.basis.reindex (finCongr pb5_dim)

private lemma finrank_E5 : Module.finrank ℚ_[5] E5 = 2 := by
  rw [pb5.finrank]
  exact pb5_dim

private lemma b5_zero : b5 0 = 1 := by
  simp [b5, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]

private lemma b5_one : b5 1 = pi5 := by
  rw [b5, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, show ((finCongr pb5_dim).symm 1 : ℕ) = 1 from rfl,
    pow_one]
  rfl

private lemma E5_eq_mk (x : E5) :
    x = algebraMap ℚ_[5] E5 (b5.repr x 0) + algebraMap ℚ_[5] E5 (b5.repr x 1) * pi5 := by
  have hsum := b5.sum_repr x
  rw [Fin.sum_univ_two, b5_zero, b5_one] at hsum
  simpa [Algebra.smul_def, mul_one] using hsum.symm

private lemma b5_repr_mk_zero (a b : ℚ_[5]) :
    b5.repr (algebraMap ℚ_[5] E5 a + algebraMap ℚ_[5] E5 b * pi5) 0 = a := by
  have h : algebraMap ℚ_[5] E5 a + algebraMap ℚ_[5] E5 b * pi5 = a • b5 0 + b • b5 1 := by
    rw [b5_zero, b5_one, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [h, map_add, map_smul, map_smul, Finsupp.coe_add, Pi.add_apply]
  simp [b5.repr_self]

private lemma b5_repr_mk_one (a b : ℚ_[5]) :
    b5.repr (algebraMap ℚ_[5] E5 a + algebraMap ℚ_[5] E5 b * pi5) 1 = b := by
  have h : algebraMap ℚ_[5] E5 a + algebraMap ℚ_[5] E5 b * pi5 = a • b5 0 + b • b5 1 := by
    rw [b5_zero, b5_one, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [h, map_add, map_smul, map_smul, Finsupp.coe_add, Pi.add_apply]
  simp [b5.repr_self]

private lemma E5_ext {x y : E5} (h0 : b5.repr x 0 = b5.repr y 0)
    (h1 : b5.repr x 1 = b5.repr y 1) : x = y := by
  rw [E5_eq_mk x, E5_eq_mk y, h0, h1]

private lemma e5_mul_coord0 (x y : E5) :
    b5.repr (x * y) 0 = b5.repr x 0 * b5.repr y 0 + 5 * (b5.repr x 1 * b5.repr y 1) := by
  conv_lhs => rw [E5_eq_mk x, E5_eq_mk y]
  have hm : (algebraMap ℚ_[5] E5 (b5.repr x 0) + algebraMap ℚ_[5] E5 (b5.repr x 1) * pi5) *
      (algebraMap ℚ_[5] E5 (b5.repr y 0) + algebraMap ℚ_[5] E5 (b5.repr y 1) * pi5) =
      algebraMap ℚ_[5] E5 (b5.repr x 0 * b5.repr y 0 + 5 * (b5.repr x 1 * b5.repr y 1)) +
      algebraMap ℚ_[5] E5 (b5.repr x 0 * b5.repr y 1 + b5.repr x 1 * b5.repr y 0) * pi5 := by
    simp only [map_add, map_mul, map_ofNat]
    rw [← pi5_sq]
    ring
  rw [hm, b5_repr_mk_zero]

private lemma e5_mul_coord1 (x y : E5) :
    b5.repr (x * y) 1 = b5.repr x 0 * b5.repr y 1 + b5.repr x 1 * b5.repr y 0 := by
  conv_lhs => rw [E5_eq_mk x, E5_eq_mk y]
  have hm : (algebraMap ℚ_[5] E5 (b5.repr x 0) + algebraMap ℚ_[5] E5 (b5.repr x 1) * pi5) *
      (algebraMap ℚ_[5] E5 (b5.repr y 0) + algebraMap ℚ_[5] E5 (b5.repr y 1) * pi5) =
      algebraMap ℚ_[5] E5 (b5.repr x 0 * b5.repr y 0 + 5 * (b5.repr x 1 * b5.repr y 1)) +
      algebraMap ℚ_[5] E5 (b5.repr x 0 * b5.repr y 1 + b5.repr x 1 * b5.repr y 0) * pi5 := by
    simp only [map_add, map_mul, map_ofNat]
    rw [← pi5_sq]
    ring
  rw [hm, b5_repr_mk_one]

private noncomputable def sigma5Fun (x : E5) : E5 :=
  algebraMap ℚ_[5] E5 (b5.repr x 0) - algebraMap ℚ_[5] E5 (b5.repr x 1) * pi5

private noncomputable def sigma5Hom : E5 →ₐ[ℚ_[5]] E5 where
  toFun := sigma5Fun
  map_one' := by
    have h10 : b5.repr (1 : E5) 0 = 1 := by simpa using b5_repr_mk_zero 1 0
    have h11 : b5.repr (1 : E5) 1 = 0 := by simpa using b5_repr_mk_one 1 0
    simp [sigma5Fun, h10, h11]
  map_mul' x y := by
    simp only [sigma5Fun, e5_mul_coord0, e5_mul_coord1, map_add, map_mul, map_ofNat]
    rw [← pi5_sq]
    ring
  map_zero' := by simp [sigma5Fun]
  map_add' x y := by
    simp only [sigma5Fun, map_add, Finsupp.coe_add, Pi.add_apply]
    ring
  commutes' r := by
    have hr0 : b5.repr (algebraMap ℚ_[5] E5 r) 0 = r := by simpa using b5_repr_mk_zero r 0
    have hr1 : b5.repr (algebraMap ℚ_[5] E5 r) 1 = 0 := by simpa using b5_repr_mk_one r 0
    change sigma5Fun (algebraMap ℚ_[5] E5 r) = algebraMap ℚ_[5] E5 r
    unfold sigma5Fun
    rw [hr0, hr1]
    simp

private lemma sigma5Hom_pi5 : sigma5Hom pi5 = -pi5 := by
  have hp0 : b5.repr pi5 0 = 0 := by simpa using b5_repr_mk_zero 0 1
  have hp1 : b5.repr pi5 1 = 1 := by simpa using b5_repr_mk_one 0 1
  simp [sigma5Hom, sigma5Fun, hp0, hp1]

private lemma sigma5Hom_invol (x : E5) : sigma5Hom (sigma5Hom x) = x := by
  conv_lhs => rw [E5_eq_mk x]
  simp only [map_add, map_mul, map_neg, AlgHom.commutes, sigma5Hom_pi5, neg_neg]
  exact (E5_eq_mk x).symm

private noncomputable def sigma5 : E5 ≃ₐ[ℚ_[5]] E5 :=
  AlgEquiv.ofAlgHom sigma5Hom sigma5Hom (AlgHom.ext sigma5Hom_invol) (AlgHom.ext sigma5Hom_invol)

private lemma sigma5_pi5 : sigma5 pi5 = -pi5 := sigma5Hom_pi5

private lemma sigma5_ne_refl : sigma5 ≠ AlgEquiv.refl := by
  intro h
  have hp : sigma5 pi5 = (AlgEquiv.refl : E5 ≃ₐ[ℚ_[5]] E5) pi5 := congrArg (fun e => e pi5) h
  rw [sigma5_pi5, AlgEquiv.coe_refl, id_eq] at hp
  have h2 : (2 : E5) * pi5 = 0 := by linear_combination -hp
  rcases mul_eq_zero.mp h2 with h2z | hpz
  · exact e5_natCast_ne_zero (by norm_num) h2z
  · exact pi5_ne_zero hpz

/-! ## Section 2: Topology on `E5` and ring of integers characterization -/

private noncomputable def e5Coord : E5 ≃ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]) := b5.equivFun

private noncomputable local instance instTopE5 : TopologicalSpace E5 :=
  TopologicalSpace.induced e5Coord inferInstance

private lemma e5Coord_inducing : Topology.IsInducing (e5Coord : E5 → Fin 2 → ℚ_[5]) := ⟨rfl⟩

private noncomputable def e5Homeo : E5 ≃ₜ (Fin 2 → ℚ_[5]) where
  toEquiv := e5Coord.toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := e5Coord_inducing.continuous_iff.mpr (by
    convert (continuous_id : Continuous (fun p : Fin 2 → ℚ_[5] => p))
    ext p i
    exact congrFun (e5Coord.apply_symm_apply p) i)

private lemma e5_t2 : T2Space E5 := e5Homeo.isEmbedding.t2Space

private lemma e5_locallyCompact : LocallyCompactSpace E5 :=
  e5Homeo.isClosedEmbedding.locallyCompactSpace

private lemma continuous_e5_add : Continuous (fun p : E5 × E5 => p.1 + p.2) := by
  rw [e5Coord_inducing.continuous_iff]
  refine continuous_pi fun i => ?_
  have hc0 : Continuous (fun p : E5 × E5 => e5Coord p.1 i) :=
    (continuous_apply i).comp (e5Homeo.continuous.comp continuous_fst)
  have hc1 : Continuous (fun p : E5 × E5 => e5Coord p.2 i) :=
    (continuous_apply i).comp (e5Homeo.continuous.comp continuous_snd)
  have hs : Continuous (fun p : E5 × E5 => (e5Coord (p.1 + p.2)) i) := by
    convert hc0.add hc1 using 1
    ext p; simp [map_add]
  exact hs

private lemma continuous_e5_neg : Continuous (fun x : E5 => -x) := by
  rw [e5Coord_inducing.continuous_iff]
  refine continuous_pi fun i => ?_
  have hc : Continuous (fun x : E5 => e5Coord x i) := (continuous_apply i).comp e5Homeo.continuous
  convert hc.neg using 1
  ext x; simp [map_neg]

private lemma continuous_e5_mul : Continuous (fun p : E5 × E5 => p.1 * p.2) := by
  rw [e5Coord_inducing.continuous_iff]
  refine continuous_pi fun i => ?_
  have hx0 : Continuous (fun p : E5 × E5 => b5.repr p.1 0) :=
    (continuous_apply 0).comp (e5Homeo.continuous.comp continuous_fst)
  have hx1 : Continuous (fun p : E5 × E5 => b5.repr p.1 1) :=
    (continuous_apply 1).comp (e5Homeo.continuous.comp continuous_fst)
  have hy0 : Continuous (fun p : E5 × E5 => b5.repr p.2 0) :=
    (continuous_apply 0).comp (e5Homeo.continuous.comp continuous_snd)
  have hy1 : Continuous (fun p : E5 × E5 => b5.repr p.2 1) :=
    (continuous_apply 1).comp (e5Homeo.continuous.comp continuous_snd)
  fin_cases i
  · have h := (hx0.mul hy0).add ((continuous_const : Continuous (fun _ : E5 × E5 => (5 : ℚ_[5]))).mul (hx1.mul hy1))
    convert h using 1
    ext p; simp [e5Coord, Module.Basis.equivFun_apply, e5_mul_coord0]
  · have h := (hx0.mul hy1).add (hx1.mul hy0)
    convert h using 1
    ext p; simp [e5Coord, Module.Basis.equivFun_apply, e5_mul_coord1]

private local instance instTopRingE5 : IsTopologicalRing E5 where
  continuous_add := continuous_e5_add
  continuous_mul := continuous_e5_mul
  continuous_neg := continuous_e5_neg

private local instance instContSMulE5 : ContinuousSMul ℚ_[5] E5 where
  continuous_smul := by
    rw [e5Coord_inducing.continuous_iff]
    refine continuous_pi fun i => ?_
    have hc : Continuous (fun p : ℚ_[5] × E5 => p.1) := continuous_fst
    have hx : Continuous (fun p : ℚ_[5] × E5 => e5Coord p.2 i) :=
      (continuous_apply i).comp (e5Homeo.continuous.comp continuous_snd)
    convert hc.mul hx using 1
    ext p; simp [map_smul, Pi.smul_apply, smul_eq_mul]

private lemma continuous_sigma5 : Continuous (sigma5 : E5 → E5) := by
  rw [e5Coord_inducing.continuous_iff]
  refine continuous_pi fun i => ?_
  have hx0 : Continuous (fun x : E5 => b5.repr x 0) :=
    (continuous_apply 0).comp e5Homeo.continuous
  have hx1 : Continuous (fun x : E5 => b5.repr x 1) :=
    (continuous_apply 1).comp e5Homeo.continuous
  have hs0 : ∀ x : E5, b5.repr (sigma5 x) 0 = b5.repr x 0 := fun x => by
    conv_lhs => rw [E5_eq_mk x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, sigma5_pi5, mul_neg, ← neg_mul,
      ← map_neg, b5_repr_mk_zero]
  have hs1 : ∀ x : E5, b5.repr (sigma5 x) 1 = -b5.repr x 1 := fun x => by
    conv_lhs => rw [E5_eq_mk x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, sigma5_pi5, mul_neg, ← neg_mul,
      ← map_neg, b5_repr_mk_one]
  fin_cases i
  · convert hx0 using 1
    ext x; simp [e5Coord, Module.Basis.equivFun_apply, hs0]
  · convert hx1.neg using 1
    ext x; simp [e5Coord, Module.Basis.equivFun_apply, hs1]

private lemma geom_sum_bound {r : ℝ} (hr : 5 ≤ r) : ∀ d : ℕ,
    ∑ i ∈ Finset.range d, r ^ i ≤ r ^ d / 4
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := geom_sum_bound hr d
    have hpos : 0 ≤ r ^ d := by positivity
    nlinarith

private lemma padic_integral_iff (x : ℚ_[5]) :
    x ∈ integralClosure ℤ_[5] ℚ_[5] ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨p, hp_monic, hp_eval⟩
    by_contra hlt
    have h5 : (5 : ℝ) ≤ ‖x‖ := by
      rcases padic_norm_le_one_or_five_le x with h | h
      · exact (hlt h).elim
      · exact h
    have hev : x ^ p.natDegree =
        -(∑ i ∈ Finset.range p.natDegree, (p.coeff i : ℚ_[5]) * x ^ i) := by
      have hp0 := hp_eval
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        ← Polynomial.leadingCoeff, hp_monic.leadingCoeff, map_one, one_mul] at hp0
      exact eq_neg_of_add_eq_zero_right hp0
    have hnorm : ‖x‖ ^ p.natDegree ≤ ∑ i ∈ Finset.range p.natDegree, ‖x‖ ^ i := by
      calc ‖x‖ ^ p.natDegree = ‖x ^ p.natDegree‖ := (norm_pow x p.natDegree).symm
        _ = ‖∑ i ∈ Finset.range p.natDegree, (p.coeff i : ℚ_[5]) * x ^ i‖ := by rw [hev, norm_neg]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖(p.coeff i : ℚ_[5]) * x ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖x‖ ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) i) (p.coeff i).prop
    have hgeom := geom_sum_bound h5 p.natDegree
    have hpow_pos : 0 < ‖x‖ ^ p.natDegree := pow_pos (by linarith) _
    linarith
  · intro hx
    let z : ℤ_[5] := ⟨x, hx⟩
    refine ⟨Polynomial.X - Polynomial.C z, Polynomial.monic_X_sub_C z, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_self x

private lemma padic_two_mul_le_one {x : ℚ_[5]} (h : ‖2 * x‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra hlt
  have h5 : (5 : ℝ) ≤ ‖x‖ := by
    rcases padic_norm_le_one_or_five_le x with h1 | h1
    · exact (hlt h1).elim
    · exact h1
  have h3 : ‖(3 : ℚ_[5])‖ ≤ 1 := padic_intCast_norm_le_one 3
  have hsub : x = 3 * (2 * x) - 5 * x := by ring
  have hle : ‖x‖ ≤ 1 + (1 / 5 : ℝ) * ‖x‖ := by
    calc ‖x‖ = ‖3 * (2 * x) - 5 * x‖ := by rw [← hsub]
      _ ≤ ‖3 * (2 * x)‖ + ‖5 * x‖ := norm_sub_le _ _
      _ = ‖(3 : ℚ_[5])‖ * ‖2 * x‖ + ‖(5 : ℚ_[5])‖ * ‖x‖ := by
          rw [norm_mul (3 : ℚ_[5]), norm_mul (5 : ℚ_[5])]
      _ ≤ 1 * 1 + (1 / 5 : ℝ) * ‖x‖ := by
          gcongr
          rw [norm_five_padic]
      _ = 1 + (1 / 5 : ℝ) * ‖x‖ := by ring
  linarith

private lemma isIntegral_of_algebraMap_E5 {x : ℚ_[5]}
    (hx : algebraMap ℚ_[5] E5 x ∈ integralClosure ℤ_[5] E5) :
    x ∈ integralClosure ℤ_[5] ℚ_[5] := by
  rcases hx with ⟨p, hp_monic, hp_eval⟩
  refine ⟨p, hp_monic, ?_⟩
  apply (algebraMap ℚ_[5] E5).injective
  rw [map_zero, ← hp_eval, Polynomial.hom_eval₂]
  rfl

private lemma e5_integral_iff (x : E5) :
    x ∈ integralClosure ℤ_[5] E5 ↔ ‖b5.repr x 0‖ ≤ 1 ∧ ‖b5.repr x 1‖ ≤ 1 := by
  constructor
  · intro hx
    let x0 := b5.repr x 0
    let x1 := b5.repr x 1
    have hsx : sigma5 x ∈ integralClosure ℤ_[5] E5 := by
      rcases hx with ⟨p, hp_monic, hp_eval⟩
      refine ⟨p, hp_monic, ?_⟩
      have hcomp : sigma5.toRingHom.comp (algebraMap ℤ_[5] E5) = algebraMap ℤ_[5] E5 := by
        ext z
        change sigma5 (algebraMap ℤ_[5] E5 z) = algebraMap ℤ_[5] E5 z
        rw [IsScalarTower.algebraMap_apply ℤ_[5] ℚ_[5] E5, AlgEquiv.commutes]
      have h2 := congrArg sigma5.toRingHom hp_eval
      rw [map_zero, Polynomial.hom_eval₂] at h2
      change Polynomial.eval₂ (sigma5.toRingHom.comp (algebraMap ℤ_[5] E5)) (sigma5 x) p = 0 at h2
      rwa [hcomp] at h2
    have hsum_int : x + sigma5 x ∈ integralClosure ℤ_[5] E5 :=
      (integralClosure ℤ_[5] E5).add_mem hx hsx
    have hprod_int : x * sigma5 x ∈ integralClosure ℤ_[5] E5 :=
      (integralClosure ℤ_[5] E5).mul_mem hx hsx
    have hsum_eq : x + sigma5 x = algebraMap ℚ_[5] E5 (2 * x0) := by
      conv_lhs => rw [E5_eq_mk x]
      simp only [map_add, map_mul, AlgEquiv.commutes, sigma5_pi5, x0, map_ofNat]
      ring
    have hprod_eq : x * sigma5 x = algebraMap ℚ_[5] E5 (x0 ^ 2 - 5 * x1 ^ 2) := by
      conv_lhs => rw [E5_eq_mk x]
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, AlgEquiv.commutes, sigma5_pi5]
      rw [← pi5_sq]
      ring
    rw [hsum_eq] at hsum_int
    rw [hprod_eq] at hprod_int
    have hx0_2 : ‖2 * x0‖ ≤ 1 := (padic_integral_iff _).mp (isIntegral_of_algebraMap_E5 hsum_int)
    have hx0 : ‖x0‖ ≤ 1 := padic_two_mul_le_one hx0_2
    have hnorm_prod : ‖x0 ^ 2 - 5 * x1 ^ 2‖ ≤ 1 :=
      (padic_integral_iff _).mp (isIntegral_of_algebraMap_E5 hprod_int)
    have h5x1 : ‖5 * x1 ^ 2‖ ≤ 2 := by
      have hsub : 5 * x1 ^ 2 = x0 ^ 2 - (x0 ^ 2 - 5 * x1 ^ 2) := by ring
      calc ‖5 * x1 ^ 2‖ = ‖x0 ^ 2 - (x0 ^ 2 - 5 * x1 ^ 2)‖ := by rw [← hsub]
        _ ≤ ‖x0 ^ 2‖ + ‖x0 ^ 2 - 5 * x1 ^ 2‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
          gcongr
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hx0
        _ = 2 := by norm_num
    have hx1 : ‖x1‖ ≤ 1 := by
      by_contra hlt
      have h5 : (5 : ℝ) ≤ ‖x1‖ := by
        rcases padic_norm_le_one_or_five_le x1 with h | h
        · exact (hlt h).elim
        · exact h
      rw [norm_mul, norm_pow, norm_five_padic] at h5x1
      nlinarith
    exact ⟨hx0, hx1⟩
  · rintro ⟨h0, h1⟩
    rw [E5_eq_mk x]
    let z0 : ℤ_[5] := ⟨b5.repr x 0, h0⟩
    let z1 : ℤ_[5] := ⟨b5.repr x 1, h1⟩
    have hi0 : algebraMap ℚ_[5] E5 (b5.repr x 0) ∈ integralClosure ℤ_[5] E5 := by
      change algebraMap ℚ_[5] E5 ((algebraMap ℤ_[5] ℚ_[5]) z0) ∈ integralClosure ℤ_[5] E5
      rw [← IsScalarTower.algebraMap_apply ℤ_[5] ℚ_[5] E5 z0]
      exact (integralClosure ℤ_[5] E5).algebraMap_mem z0
    have hi1 : algebraMap ℚ_[5] E5 (b5.repr x 1) ∈ integralClosure ℤ_[5] E5 := by
      change algebraMap ℚ_[5] E5 ((algebraMap ℤ_[5] ℚ_[5]) z1) ∈ integralClosure ℤ_[5] E5
      rw [← IsScalarTower.algebraMap_apply ℤ_[5] ℚ_[5] E5 z1]
      exact (integralClosure ℤ_[5] E5).algebraMap_mem z1
    have hpi : pi5 ∈ integralClosure ℤ_[5] E5 :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (5 : ℤ_[5]),
        Polynomial.monic_X_pow_sub_C _ (by decide), by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          simp only [map_ofNat, pi5_sq, sub_self]⟩
    exact (integralClosure ℤ_[5] E5).add_mem hi0 ((integralClosure ℤ_[5] E5).mul_mem hi1 hpi)

private lemma isOpen_OE5 : IsOpen ((integralClosure ℤ_[5] E5 : Subalgebra ℤ_[5] E5) : Set E5) := by
  have hset : ((integralClosure ℤ_[5] E5 : Subalgebra ℤ_[5] E5) : Set E5) =
      e5Homeo ⁻¹' ((fun p : Fin 2 → ℚ_[5] => p 0) ⁻¹' {x : ℚ_[5] | ‖x‖ ≤ 1} ∩
        (fun p : Fin 2 → ℚ_[5] => p 1) ⁻¹' {x : ℚ_[5] | ‖x‖ ≤ 1}) := by
    ext x
    simp [SetLike.mem_coe, e5_integral_iff, e5Homeo, e5Coord, Module.Basis.equivFun_apply]
  rw [hset]
  exact ((isOpen_padicUnitBall.preimage (continuous_apply 0)).inter
    (isOpen_padicUnitBall.preimage (continuous_apply 1))).preimage e5Homeo.continuous

private lemma isCompact_OE5 : IsCompact ((integralClosure ℤ_[5] E5 : Subalgebra ℤ_[5] E5) : Set E5) := by
  have hset : ((integralClosure ℤ_[5] E5 : Subalgebra ℤ_[5] E5) : Set E5) =
      e5Homeo ⁻¹' (Set.pi Set.univ fun _ : Fin 2 => {y : ℚ_[5] | ‖y‖ ≤ 1}) := by
    ext x
    simp [Set.mem_preimage, SetLike.mem_coe, e5_integral_iff, e5Homeo, e5Coord,
      Module.Basis.equivFun_apply, Fin.forall_fin_two]
  rw [hset]
  exact e5Homeo.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_padicUnitBall)

/-! ## Section 3: Constructing `i ∈ ℤ_[5]` with `i ^ 2 = -1` and `‖i - 2‖ ≤ 1 / 5` -/

private def seqI : ℕ → ℤ
  | 0 => 2
  | k + 1 => seqI k + (seqI k ^ 2 + 1)

private lemma seqI_prop : ∀ k : ℕ, (5 : ℤ) ∣ (seqI k - 2) ∧ (5 : ℤ) ^ (k + 1) ∣ (seqI k ^ 2 + 1)
  | 0 => ⟨⟨0, by simp [seqI]⟩, ⟨1, by simp [seqI]⟩⟩
  | k + 1 => by
    rcases seqI_prop k with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨⟨u + 5 ^ k * v, ?_⟩, ⟨v * (1 + 2 * u + 5 ^ k * v), ?_⟩⟩
    · simp only [seqI]
      have hsk : seqI k = 2 + 5 * u := by linarith
      have hsq : seqI k ^ 2 + 1 = 5 ^ (k + 1) * v := hv
      rw [pow_succ 5 k] at hsq
      linarith
    · simp only [seqI]
      have hsk : seqI k = 2 + 5 * u := by linarith
      have hsq : seqI k ^ 2 + 1 = 5 ^ (k + 1) * v := hv
      calc (seqI k + (seqI k ^ 2 + 1)) ^ 2 + 1
          = (seqI k ^ 2 + 1) * (1 + 2 * seqI k + (seqI k ^ 2 + 1)) := by ring
        _ = (5 ^ (k + 1) * v) * (1 + 2 * (2 + 5 * u) + 5 ^ (k + 1) * v) := by rw [hsq, hsk]
        _ = 5 ^ (k + 1 + 1) * (v * (1 + 2 * u + 5 ^ k * v)) := by rw [pow_succ 5 k]; ring

private lemma padic_norm_five_pow_mul (m : ℕ) (z : ℤ) :
    ‖((5 : ℤ) ^ m * z : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ m := by
  push_cast
  rw [norm_mul, norm_pow, norm_five_padic]
  have hz : ‖(z : ℚ_[5])‖ ≤ 1 := padic_intCast_norm_le_one z
  have hpos : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ m := by positivity
  simpa using mul_le_of_le_one_right hpos hz

private lemma exists_sqrt_neg_one_padic :
    ∃ i0 : ℚ_[5], i0 ^ 2 = -1 ∧ ‖i0 - 2‖ ≤ (1 / 5 : ℝ) := by
  let s : ℕ → ℚ_[5] := fun k => (seqI k : ℚ_[5])
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_geometric (1 / 5 : ℝ) (1 / 5 : ℝ) (by norm_num) fun k => ?_
    rcases (seqI_prop k).2 with ⟨v, hv⟩
    rw [dist_eq_norm, show s k - s (k + 1) = -((seqI k ^ 2 + 1 : ℤ) : ℚ_[5]) by
      simp [s, seqI], norm_neg, hv]
    simpa [pow_succ, mul_comm] using padic_norm_five_pow_mul (k + 1) v
  obtain ⟨i0, hi0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsq : i0 ^ 2 + 1 = 0 := by
    have hlim : Filter.Tendsto (fun k => s k ^ 2 + 1) Filter.atTop (nhds (i0 ^ 2 + 1)) :=
      (hi0.pow 2).add tendsto_const_nhds
    have hzero : Filter.Tendsto (fun k => s k ^ 2 + 1) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 5 : ℝ) < 1)
      refine ⟨N, fun k hk => ?_⟩
      rcases (seqI_prop k).2 with ⟨v, hv⟩
      rw [dist_zero_right]
      have heq : s k ^ 2 + 1 = ((5 : ℤ) ^ (k + 1) * v : ℚ_[5]) := by
        push_cast [s]; exact_mod_cast hv
      rw [heq]
      calc ‖((5 : ℤ) ^ (k + 1) * v : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ (k + 1) :=
            padic_norm_five_pow_mul (k + 1) v
        _ ≤ (1 / 5 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < ε := hN
    exact tendsto_nhds_unique hlim hzero
  have hmod : ‖i0 - 2‖ ≤ (1 / 5 : ℝ) := by
    have hlim : Filter.Tendsto (fun k => ‖s k - 2‖) Filter.atTop (nhds ‖i0 - 2‖) :=
      (hi0.sub tendsto_const_nhds).norm
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
    rcases (seqI_prop k).1 with ⟨u, hu⟩
    have heq : s k - 2 = ((5 : ℤ) ^ 1 * u : ℚ_[5]) := by
      push_cast [s]; exact_mod_cast hu
    rw [heq]
    simpa using padic_norm_five_pow_mul 1 u
  exact ⟨i0, eq_neg_of_add_eq_zero_left hsq, hmod⟩

/-! ## Section 4: Lattice `L5'`, maximality, and stabilizer structure -/

private noncomputable def i0 : ℚ_[5] := Classical.choose exists_sqrt_neg_one_padic

private lemma i0_sq : i0 ^ 2 = -1 := (Classical.choose_spec exists_sqrt_neg_one_padic).1

private lemma i0_mod5 : ‖i0 - 2‖ ≤ (1 / 5 : ℝ) :=
  (Classical.choose_spec exists_sqrt_neg_one_padic).2

private lemma i0_norm_le_one : ‖i0‖ ≤ 1 := by
  have hlt : ‖i0‖ < 5 := by
    calc ‖i0‖ = ‖(i0 - 2) + 2‖ := by ring_nf
      _ ≤ ‖i0 - 2‖ + ‖(2 : ℚ_[5])‖ := norm_add_le _ _
      _ ≤ 1 / 5 + 1 := add_le_add i0_mod5 (padic_intCast_norm_le_one 2)
      _ < 5 := by norm_num
  exact (padic_norm_lt_five_iff i0).mp hlt

private noncomputable def iE : E5 := algebraMap ℚ_[5] E5 i0

private lemma iE_sq : iE ^ 2 = -1 := by
  rw [iE, ← map_pow, i0_sq, map_neg, map_one]

private lemma sigma5_iE : sigma5 iE = iE := AlgEquiv.commutes sigma5 i0

private lemma iE_mem_OE5 : iE ∈ integralClosure ℤ_[5] E5 := by
  rw [e5_integral_iff, iE]
  have h0 : b5.repr (algebraMap ℚ_[5] E5 i0) 0 = i0 := by simpa using b5_repr_mk_zero i0 0
  have h1 : b5.repr (algebraMap ℚ_[5] E5 i0) 1 = 0 := by simpa using b5_repr_mk_one i0 0
  rw [h0, h1, norm_zero]
  exact ⟨i0_norm_le_one, zero_le_one⟩

private lemma half_norm_le_one : ‖((2 : ℚ_[5])⁻¹)‖ ≤ 1 := by
  apply padic_two_mul_le_one
  have h2 : (2 : ℚ_[5]) ≠ 0 := by norm_num
  rw [mul_inv_cancel₀ h2, norm_one]

private lemma half_E5_mem_OE5 : ((2 : E5)⁻¹) ∈ integralClosure ℤ_[5] E5 := by
  have heq : (2 : E5)⁻¹ = algebraMap ℚ_[5] E5 (2 : ℚ_[5])⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [heq, e5_integral_iff]
  have h0 : b5.repr (algebraMap ℚ_[5] E5 (2 : ℚ_[5])⁻¹) 0 = (2 : ℚ_[5])⁻¹ := by
    simpa using b5_repr_mk_zero (2 : ℚ_[5])⁻¹ 0
  have h1 : b5.repr (algebraMap ℚ_[5] E5 (2 : ℚ_[5])⁻¹) 1 = 0 := by
    simpa using b5_repr_mk_one (2 : ℚ_[5])⁻¹ 0
  rw [h0, h1, norm_zero]
  exact ⟨half_norm_le_one, zero_le_one⟩

private lemma two_norm_ge : (4 / 5 : ℝ) ≤ ‖(2 : ℚ_[5])‖ := by
  have h1 : (1 : ℝ) ≤ ‖(3 : ℚ_[5]) * 2 - 5‖ := by
    have : (3 : ℚ_[5]) * 2 - 5 = 1 := by norm_num
    rw [this, norm_one]
  calc (4 / 5 : ℝ) = 1 - 1 / 5 := by norm_num
    _ ≤ ‖(3 : ℚ_[5]) * 2 - 5‖ - ‖(5 : ℚ_[5])‖ := by
        rw [norm_five_padic]
        exact sub_le_sub_right h1 (1 / 5)
    _ ≤ ‖(3 : ℚ_[5]) * 2‖ := by
        rw [sub_le_iff_le_add]
        exact norm_sub_le ((3 : ℚ_[5]) * 2) 5
    _ = ‖(3 : ℚ_[5])‖ * ‖(2 : ℚ_[5])‖ := norm_mul _ _
    _ ≤ 1 * ‖(2 : ℚ_[5])‖ := mul_le_mul_of_nonneg_right (padic_intCast_norm_le_one 3) (norm_nonneg _)
    _ = ‖(2 : ℚ_[5])‖ := one_mul _

private lemma two_div_five_not_mem_OE5 : (2 * pi5⁻¹) ∉ integralClosure ℤ_[5] E5 := by
  intro hmem
  rw [e5_integral_iff] at hmem
  have heq : 2 * pi5⁻¹ = algebraMap ℚ_[5] E5 0 + algebraMap ℚ_[5] E5 (2 / 5 : ℚ_[5]) * pi5 := by
    rw [map_zero, zero_add, div_eq_mul_inv, map_mul, map_inv₀]
    have hpi : (algebraMap ℚ_[5] E5 5)⁻¹ * pi5 = pi5⁻¹ := by
      have h5 : algebraMap ℚ_[5] E5 5 = pi5 * pi5 := by
        simpa [← pow_two, pi5_sq] using map_ofNat (algebraMap ℚ_[5] E5) 5
      rw [h5]
      field_simp [pi5_ne_zero]
    rw [mul_assoc, hpi, map_ofNat]
  rw [heq, b5_repr_mk_one] at hmem
  have hle := hmem.2
  have hnorm : ‖(2 / 5 : ℚ_[5])‖ = 5 * ‖(2 : ℚ_[5])‖ := by
    rw [div_eq_mul_inv, norm_mul, norm_inv, norm_five_padic]
    ring
  rw [hnorm] at hle
  linarith [two_norm_ge]

private noncomputable def v0 : Fin 2 → E5 := ![pi5⁻¹, iE * pi5⁻¹]
private noncomputable def w0 : Fin 2 → E5 := ![(2 : E5)⁻¹, -iE * (2 : E5)⁻¹]

private noncomputable def C5 : Matrix (Fin 2) (Fin 2) E5 :=
  !![pi5⁻¹, (2 : E5)⁻¹; iE * pi5⁻¹, -iE * (2 : E5)⁻¹]

private noncomputable def C5_inv : Matrix (Fin 2) (Fin 2) E5 :=
  !![pi5 / 2, -iE * pi5 / 2; 1, iE]

private lemma C5_mul_inv : C5 * C5_inv = 1 := by
  ext a b
  have h2ne : (2 : E5) ≠ 0 := e5_natCast_ne_zero (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [C5, C5_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [pi5_ne_zero, h2ne] <;>
    (ring_nf; try rw [iE_sq]; ring)

private lemma C5_inv_mul : C5_inv * C5 = 1 := by
  ext a b
  have h2ne : (2 : E5) ≠ 0 := e5_natCast_ne_zero (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [C5, C5_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [pi5_ne_zero, h2ne] <;>
    (ring_nf; try rw [iE_sq]; ring)

private lemma C5_mulVec_basis0 : C5.mulVec ![1, 0] = v0 := by
  ext a
  fin_cases a <;> simp [C5, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma C5_mulVec_basis1 : C5.mulVec ![0, 1] = w0 := by
  ext a
  fin_cases a <;> simp [C5, w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma oe5_smul_eq (c : integralClosure ℤ_[5] E5) (y : E5) : c • y = c.1 * y := rfl

private lemma mem_L5_iff (x : Fin 2 → E5) :
    x ∈ stdLattice 5 E5 2 ↔ x 0 ∈ integralClosure ℤ_[5] E5 ∧ x 1 ∈ integralClosure ℤ_[5] E5 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, rfl⟩
      fin_cases i <;> simp [(integralClosure ℤ_[5] E5).zero_mem, (integralClosure ℤ_[5] E5).one_mem]
    · exact ⟨(integralClosure ℤ_[5] E5).zero_mem, (integralClosure ℤ_[5] E5).zero_mem⟩
    · intro a b _ _ ha hb
      exact ⟨(integralClosure ℤ_[5] E5).add_mem ha.1 hb.1,
        (integralClosure ℤ_[5] E5).add_mem ha.2 hb.2⟩
    · intro c a _ ha
      exact ⟨(integralClosure ℤ_[5] E5).mul_mem c.2 ha.1,
        (integralClosure ℤ_[5] E5).mul_mem c.2 ha.2⟩
  · rintro ⟨h0, h1⟩
    let c0 : integralClosure ℤ_[5] E5 := ⟨x 0, h0⟩
    let c1 : integralClosure ℤ_[5] E5 := ⟨x 1, h1⟩
    have hx_eq : x = c0 • Pi.single 0 (1 : E5) + c1 • Pi.single 1 (1 : E5) := by
      ext i
      fin_cases i <;> simp [c0, c1, Pi.smul_apply, oe5_smul_eq]
    rw [hx_eq]
    exact (stdLattice 5 E5 2).add_mem
      ((stdLattice 5 E5 2).smul_mem c0 (Submodule.subset_span ⟨0, rfl⟩))
      ((stdLattice 5 E5 2).smul_mem c1 (Submodule.subset_span ⟨1, rfl⟩))

private noncomputable def L5' : Submodule (integralClosure ℤ_[5] E5) (Fin 2 → E5) :=
  Submodule.span (integralClosure ℤ_[5] E5) {v0, w0}

private lemma mem_L5'_iff (x : Fin 2 → E5) :
    x ∈ L5' ↔ C5_inv.mulVec x 0 ∈ integralClosure ℤ_[5] E5 ∧
      C5_inv.mulVec x 1 ∈ integralClosure ℤ_[5] E5 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | rfl
      · rw [← C5_mulVec_basis0, Matrix.mulVec_mulVec, C5_inv_mul, Matrix.one_mulVec]
        exact ⟨(integralClosure ℤ_[5] E5).one_mem, (integralClosure ℤ_[5] E5).zero_mem⟩
      · rw [← C5_mulVec_basis1, Matrix.mulVec_mulVec, C5_inv_mul, Matrix.one_mulVec]
        exact ⟨(integralClosure ℤ_[5] E5).zero_mem, (integralClosure ℤ_[5] E5).one_mem⟩
    · simp [(integralClosure ℤ_[5] E5).zero_mem]
    · intro a b _ _ ha hb
      simp only [Matrix.mulVec_add, Pi.add_apply]
      exact ⟨(integralClosure ℤ_[5] E5).add_mem ha.1 hb.1,
        (integralClosure ℤ_[5] E5).add_mem ha.2 hb.2⟩
    · intro c a _ ha
      have hsm : C5_inv.mulVec (c • a) = fun i => c.1 * C5_inv.mulVec a i := by
        ext i
        change C5_inv.mulVec (c.1 • a) i = c.1 * C5_inv.mulVec a i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsm]
      exact ⟨(integralClosure ℤ_[5] E5).mul_mem c.2 ha.1,
        (integralClosure ℤ_[5] E5).mul_mem c.2 ha.2⟩
  · rintro ⟨h0, h1⟩
    let c0 : integralClosure ℤ_[5] E5 := ⟨C5_inv.mulVec x 0, h0⟩
    let c1 : integralClosure ℤ_[5] E5 := ⟨C5_inv.mulVec x 1, h1⟩
    have hx_eq : x = c0 • v0 + c1 • w0 := by
      have hcc : C5.mulVec (C5_inv.mulVec x) = x := by
        rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
      conv_lhs => rw [← hcc]
      ext i
      fin_cases i <;> simp [C5, v0, w0, c0, c1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        oe5_smul_eq] <;> ring
    rw [hx_eq]
    exact L5'.add_mem
      (L5'.smul_mem c0 (Submodule.subset_span (Set.mem_insert _ _)))
      (L5'.smul_mem c1 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma pi5_mem_OE5 : pi5 ∈ integralClosure ℤ_[5] E5 := by
  rw [e5_integral_iff]
  have h0 : b5.repr pi5 0 = 0 := by simpa using b5_repr_mk_zero 0 1
  have h1 : b5.repr pi5 1 = 1 := by simpa using b5_repr_mk_one 0 1
  rw [h0, h1, norm_zero, norm_one]
  exact ⟨zero_le_one, le_rfl⟩

private lemma L5_le_L5' : stdLattice 5 E5 2 ≤ L5' := by
  intro x hx
  rw [mem_L5_iff] at hx
  rw [mem_L5'_iff]
  have hpi2 : pi5 / 2 ∈ integralClosure ℤ_[5] E5 := by
    rw [div_eq_mul_inv]
    exact (integralClosure ℤ_[5] E5).mul_mem pi5_mem_OE5 half_E5_mem_OE5
  have hc0 : C5_inv.mulVec x 0 = (pi5 / 2) * x 0 + (-iE * (pi5 / 2)) * x 1 := by
    simp [C5_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hc1 : C5_inv.mulVec x 1 = x 0 + iE * x 1 := by
    simp [C5_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hc0, hc1]
  refine ⟨(integralClosure ℤ_[5] E5).add_mem
      ((integralClosure ℤ_[5] E5).mul_mem hpi2 hx.1)
      ((integralClosure ℤ_[5] E5).mul_mem
        ((integralClosure ℤ_[5] E5).mul_mem ((integralClosure ℤ_[5] E5).neg_mem iE_mem_OE5) hpi2) hx.2),
    (integralClosure ℤ_[5] E5).add_mem hx.1
      ((integralClosure ℤ_[5] E5).mul_mem iE_mem_OE5 hx.2)⟩

private lemma hermForm_C5_mulVec (α β : Fin 2 → E5) :
    hermForm sigma5 2 (C5.mulVec α) (C5.mulVec β) =
      (α 0 * sigma5 (β 1) - α 1 * sigma5 (β 0)) * pi5⁻¹ := by
  have h2ne : (2 : E5) ≠ 0 := e5_natCast_ne_zero (by norm_num)
  have hσ2 : sigma5 (2 : E5) = 2 := by simpa using map_ofNat sigma5 2
  have hσ2inv : sigma5 ((2 : E5)⁻¹) = (2 : E5)⁻¹ := by rw [map_inv₀, hσ2]
  have hσpiinv : sigma5 (pi5⁻¹) = -pi5⁻¹ := by rw [map_inv₀, sigma5_pi5, inv_neg]
  have hx0 : C5.mulVec α 0 = α 0 * pi5⁻¹ + α 1 * (2 : E5)⁻¹ := by
    simp [C5, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hx1 : C5.mulVec α 1 = α 0 * (iE * pi5⁻¹) + α 1 * (-iE * (2 : E5)⁻¹) := by
    simp [C5, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hy0 : sigma5 (C5.mulVec β 0) = sigma5 (β 0) * -pi5⁻¹ + sigma5 (β 1) * (2 : E5)⁻¹ := by
    simp [C5, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, hσ2inv, hσpiinv]; ring
  have hy1 : sigma5 (C5.mulVec β 1) =
      sigma5 (β 0) * (iE * -pi5⁻¹) + sigma5 (β 1) * (-iE * (2 : E5)⁻¹) := by
    simp [C5, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, map_neg,
      sigma5_iE, hσ2inv, hσpiinv]; ring
  simp only [hermForm, Fin.sum_univ_two, Fin.isValue, hx0, hx1, hy0, hy1]
  have h2mul : (2 : E5) * (2 : E5)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  calc (α 0 * pi5⁻¹ + α 1 * (2 : E5)⁻¹) * (sigma5 (β 0) * -pi5⁻¹ + sigma5 (β 1) * (2 : E5)⁻¹) +
        (α 0 * (iE * pi5⁻¹) + α 1 * (-iE * (2 : E5)⁻¹)) *
          (sigma5 (β 0) * (iE * -pi5⁻¹) + sigma5 (β 1) * (-iE * (2 : E5)⁻¹))
      = -(iE ^ 2 + 1) * (α 0 * sigma5 (β 0) * (pi5⁻¹ * pi5⁻¹)) +
        (iE ^ 2 + 1) * (α 1 * sigma5 (β 1) * ((2 : E5)⁻¹ * (2 : E5)⁻¹)) +
        (1 - iE ^ 2) * (α 0 * sigma5 (β 1) * (pi5⁻¹ * (2 : E5)⁻¹)) -
        (1 - iE ^ 2) * (α 1 * sigma5 (β 0) * ((2 : E5)⁻¹ * pi5⁻¹)) := by ring
    _ = 2 * (α 0 * sigma5 (β 1) * (pi5⁻¹ * (2 : E5)⁻¹)) -
        2 * (α 1 * sigma5 (β 0) * ((2 : E5)⁻¹ * pi5⁻¹)) := by rw [iE_sq]; ring
    _ = (2 * (2 : E5)⁻¹) * (α 0 * sigma5 (β 1) - α 1 * sigma5 (β 0)) * pi5⁻¹ := by ring
    _ = (α 0 * sigma5 (β 1) - α 1 * sigma5 (β 0)) * pi5⁻¹ := by rw [h2mul, one_mul]

/-! ## Section 5: Maximality of `L5'`, Stabilizer Inequality, and Haar Discrepancy -/

private lemma sigma5_eq (a b : ℚ_[5]) :
    sigma5 (algebraMap ℚ_[5] E5 a + algebraMap ℚ_[5] E5 b * pi5) =
      algebraMap ℚ_[5] E5 a - algebraMap ℚ_[5] E5 b * pi5 := by
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, sigma5_pi5]
  ring

private lemma sigma5_sigma5 (x : E5) : sigma5 (sigma5 x) = x := by
  conv_rhs => rw [E5_eq_mk x]
  conv_lhs => rw [E5_eq_mk x]
  rw [sigma5_eq, sub_eq_add_neg, ← neg_mul, ← map_neg, sigma5_eq, map_neg, neg_mul, sub_neg_eq_add]

private lemma sigma5_mem_OE5 {x : E5} (hx : x ∈ integralClosure ℤ_[5] E5) :
    sigma5 x ∈ integralClosure ℤ_[5] E5 := by
  rw [e5_integral_iff] at hx ⊢
  have hs : sigma5 x = algebraMap ℚ_[5] E5 (b5.repr x 0) +
      algebraMap ℚ_[5] E5 (-b5.repr x 1) * pi5 := by
    conv_lhs => rw [E5_eq_mk x]
    rw [sigma5_eq, map_neg]
    ring
  rw [hs, b5_repr_mk_zero, b5_repr_mk_one, norm_neg]
  exact hx

private lemma add_sigma5_eq (x : E5) :
    x + sigma5 x = algebraMap ℚ_[5] E5 (2 * b5.repr x 0) := by
  conv_lhs => rw [E5_eq_mk x, sigma5_eq]
  rw [map_mul, map_ofNat]
  ring

private lemma sub_sigma5_eq (x : E5) :
    x - sigma5 x = algebraMap ℚ_[5] E5 (2 * b5.repr x 1) * pi5 := by
  conv_lhs => rw [E5_eq_mk x, sigma5_eq]
  rw [map_mul, map_ofNat]
  ring

private lemma b5_repr_mul_pi5_inv_parts (x : E5) :
    x * pi5⁻¹ = algebraMap ℚ_[5] E5 (b5.repr x 1) +
      algebraMap ℚ_[5] E5 (b5.repr x 0 / 5) * pi5 := by
  have h5 : algebraMap ℚ_[5] E5 (5 : ℚ_[5]) = pi5 * pi5 := by
    simpa [← pow_two, pi5_sq] using map_ofNat (algebraMap ℚ_[5] E5) 5
  have h5ne : algebraMap ℚ_[5] E5 (5 : ℚ_[5]) ≠ 0 := by
    rw [map_ofNat]
    exact e5_natCast_ne_zero (by norm_num)
  have hpi : pi5⁻¹ = (algebraMap ℚ_[5] E5 5)⁻¹ * pi5 := by
    rw [h5]
    field_simp [pi5_ne_zero]
  conv_lhs => rw [E5_eq_mk x, hpi]
  rw [div_eq_mul_inv, map_mul, map_inv₀]
  calc (algebraMap ℚ_[5] E5 (b5.repr x 0) + algebraMap ℚ_[5] E5 (b5.repr x 1) * pi5) *
        ((algebraMap ℚ_[5] E5 5)⁻¹ * pi5)
      = algebraMap ℚ_[5] E5 (b5.repr x 1) * ((algebraMap ℚ_[5] E5 5)⁻¹ * (pi5 * pi5)) +
        algebraMap ℚ_[5] E5 (b5.repr x 0) * (algebraMap ℚ_[5] E5 5)⁻¹ * pi5 := by ring
    _ = algebraMap ℚ_[5] E5 (b5.repr x 1) +
        algebraMap ℚ_[5] E5 (b5.repr x 0) * (algebraMap ℚ_[5] E5 5)⁻¹ * pi5 := by
        rw [← h5, inv_mul_cancel₀ h5ne, mul_one]

private lemma b5_repr_mul_pi5_inv_zero (x : E5) :
    b5.repr (x * pi5⁻¹) 0 = b5.repr x 1 := by
  rw [b5_repr_mul_pi5_inv_parts, b5_repr_mk_zero]

private lemma mul_pi5_inv_mem_OE5_of {x : E5}
    (h0 : ‖b5.repr x 0‖ ≤ 1 / 5) (h1 : ‖b5.repr x 1‖ ≤ 1) :
    x * pi5⁻¹ ∈ integralClosure ℤ_[5] E5 := by
  rw [e5_integral_iff, b5_repr_mul_pi5_inv_parts, b5_repr_mk_zero, b5_repr_mk_one]
  refine ⟨h1, ?_⟩
  rw [div_eq_mul_inv, norm_mul, norm_inv, norm_five_padic]
  linarith

private lemma hermForm_conj (u v : Fin 2 → E5) :
    hermForm sigma5 2 u v = sigma5 (hermForm sigma5 2 v u) := by
  simp only [hermForm, Fin.sum_univ_two, map_add, map_mul, sigma5_sigma5]
  ring

private lemma hermForm_add_both (u v : Fin 2 → E5) :
    hermForm sigma5 2 (u + v) (u + v) - hermForm sigma5 2 u u - hermForm sigma5 2 v v =
      hermForm sigma5 2 u v + sigma5 (hermForm sigma5 2 u v) := by
  have hc : hermForm sigma5 2 v u = sigma5 (hermForm sigma5 2 u v) := hermForm_conj v u
  rw [← hc]
  simp only [hermForm, Fin.sum_univ_two, Pi.add_apply, map_add]
  ring

private lemma L5'_isFullLattice : IsFullLattice L5' := by
  refine ⟨⟨{v0, w0}, ?_⟩, ?_⟩
  · simp [L5', Finset.coe_insert, Finset.coe_singleton]
  · rw [eq_top_iff]
    intro x _
    have h0mem : Pi.single 0 (1 : E5) ∈ L5' :=
      L5_le_L5' (Submodule.subset_span ⟨0, rfl⟩)
    have h1mem : Pi.single 1 (1 : E5) ∈ L5' :=
      L5_le_L5' (Submodule.subset_span ⟨1, rfl⟩)
    have hx : x = x 0 • Pi.single 0 (1 : E5) + x 1 • Pi.single 1 (1 : E5) := by
      ext i
      fin_cases i <;> simp
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span h0mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1mem))

private lemma L5'_isHermitianIntegral :
    IsHermitianIntegralLattice 5 ℚ_[5] E5 sigma5 2 L5' := by
  refine ⟨L5'_isFullLattice, ?_⟩
  intro x hx
  let α : Fin 2 → E5 := C5_inv.mulVec x
  have hα : α 0 ∈ integralClosure ℤ_[5] E5 ∧ α 1 ∈ integralClosure ℤ_[5] E5 :=
    (mem_L5'_iff x).mp hx
  have hx_eq : C5.mulVec α = x := by
    change C5.mulVec (C5_inv.mulVec x) = x
    rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
  let z : E5 := α 0 * sigma5 (α 1)
  have hz : z ∈ integralClosure ℤ_[5] E5 :=
    (integralClosure ℤ_[5] E5).mul_mem hα.1 (sigma5_mem_OE5 hα.2)
  have hσz : sigma5 z = α 1 * sigma5 (α 0) := by
    simp only [z, map_mul, sigma5_sigma5]
    ring
  have hform : hermForm sigma5 2 x x = algebraMap ℚ_[5] E5 (2 * b5.repr z 1) := by
    conv_lhs => rw [← hx_eq]
    rw [hermForm_C5_mulVec]
    have hsub : α 0 * sigma5 (α 1) - α 1 * sigma5 (α 0) = z - sigma5 z := by
      rw [hσz]
    rw [hsub, sub_sigma5_eq, mul_assoc, mul_inv_cancel₀ pi5_ne_zero, mul_one]
  have hz' : ‖b5.repr z 0‖ ≤ 1 ∧ ‖b5.repr z 1‖ ≤ 1 := by rwa [← e5_integral_iff]
  have hnorm : ‖2 * b5.repr z 1‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (padic_intCast_norm_le_one 2) (norm_nonneg _) hz'.2
  let a5 : ℤ_[5] := ⟨2 * b5.repr z 1, hnorm⟩
  have ha_mem : 2 * b5.repr z 1 ∈ integralClosure ℤ_[5] ℚ_[5] := by
    have hmem := (integralClosure ℤ_[5] ℚ_[5]).algebraMap_mem a5
    have hcoe : algebraMap ℤ_[5] ℚ_[5] a5 = 2 * b5.repr z 1 := rfl
    rwa [hcoe] at hmem
  exact ⟨⟨2 * b5.repr z 1, ha_mem⟩, hform.symm⟩

private lemma integral_two_hermForm_real
    (M : Submodule (integralClosure ℤ_[5] E5) (Fin 2 → E5))
    (hM : IsHermitianIntegralLattice 5 ℚ_[5] E5 sigma5 2 M)
    {y u : Fin 2 → E5} (hy : y ∈ M) (hu : u ∈ M) :
    ‖b5.repr (hermForm sigma5 2 y u) 0‖ ≤ 1 := by
  rcases hM.2 (y + u) (M.add_mem hy hu) with ⟨ayu, hayu⟩
  rcases hM.2 y hy with ⟨ay, hay⟩
  rcases hM.2 u hu with ⟨au, hau⟩
  have hayu_le : ‖(ayu : ℚ_[5])‖ ≤ 1 := by have h := ayu.2; rwa [padic_integral_iff] at h
  have hay_le : ‖(ay : ℚ_[5])‖ ≤ 1 := by have h := ay.2; rwa [padic_integral_iff] at h
  have hau_le : ‖(au : ℚ_[5])‖ ≤ 1 := by have h := au.2; rwa [padic_integral_iff] at h
  have hdiff : algebraMap ℚ_[5] E5 ((ayu : ℚ_[5]) - ay - au) =
      algebraMap ℚ_[5] E5 (2 * b5.repr (hermForm sigma5 2 y u) 0) := by
    rw [map_sub, map_sub, hayu, hay, hau, hermForm_add_both, add_sigma5_eq]
  have hq : ((ayu : ℚ_[5]) - ay - au) = 2 * b5.repr (hermForm sigma5 2 y u) 0 :=
    (algebraMap ℚ_[5] E5).injective hdiff
  have hnorm_lt : ‖2 * b5.repr (hermForm sigma5 2 y u) 0‖ < 5 := by
    rw [← hq]
    have hle : ‖(ayu : ℚ_[5]) - ay - au‖ ≤
        ‖(ayu : ℚ_[5])‖ + ‖(ay : ℚ_[5])‖ + ‖(au : ℚ_[5])‖ := by
      linarith [norm_sub_le ((ayu : ℚ_[5]) - ay) au, norm_sub_le (ayu : ℚ_[5]) ay]
    linarith
  rw [padic_norm_lt_five_iff] at hnorm_lt
  exact padic_two_mul_le_one hnorm_lt

private lemma L5'_isMaximalIntegral :
    IsMaximalIntegralLattice 5 ℚ_[5] E5 sigma5 2 L5' := by
  refine ⟨L5'_isHermitianIntegral, ?_⟩
  intro M hLM hM
  refine le_antisymm ?_ hLM
  intro y hy
  rw [mem_L5'_iff]
  let β : Fin 2 → E5 := C5_inv.mulVec y
  have hy_eq : C5.mulVec β = y := by
    change C5.mulVec (C5_inv.mulVec y) = y
    rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
  let piOE : integralClosure ℤ_[5] E5 := ⟨pi5, pi5_mem_OE5⟩
  have hv0 : v0 ∈ M := hLM (Submodule.subset_span (Set.mem_insert _ _))
  have hw0 : w0 ∈ M := hLM (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hpiv0 : piOE • v0 ∈ M := M.smul_mem piOE hv0
  have hpiw0 : piOE • w0 ∈ M := M.smul_mem piOE hw0
  have h11 : ‖b5.repr (β 1) 1‖ ≤ 1 := by
    have h := integral_two_hermForm_real M hM hy hv0
    have hform : hermForm sigma5 2 y v0 = -(β 1) * pi5⁻¹ := by
      conv_lhs => rw [← hy_eq, ← C5_mulVec_basis0]
      rw [hermForm_C5_mulVec]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one]
    rw [hform, neg_mul, map_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg,
      b5_repr_mul_pi5_inv_zero] at h
    exact h
  have h10 : ‖b5.repr (β 1) 0‖ ≤ 1 := by
    have h := integral_two_hermForm_real M hM hy hpiv0
    have hpiv0_eq : C5.mulVec ![pi5, 0] = piOE • v0 := by
      ext i
      fin_cases i <;> simp [C5, v0, piOE, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, oe5_smul_eq] <;> ring
    have hform : hermForm sigma5 2 y (piOE • v0) = β 1 := by
      conv_lhs => rw [← hy_eq, ← hpiv0_eq]
      rw [hermForm_C5_mulVec]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sigma5_pi5]
      field_simp [pi5_ne_zero]
    rw [hform] at h
    exact h
  have h01 : ‖b5.repr (β 0) 1‖ ≤ 1 := by
    have h := integral_two_hermForm_real M hM hy hw0
    have hform : hermForm sigma5 2 y w0 = β 0 * pi5⁻¹ := by
      conv_lhs => rw [← hy_eq, ← C5_mulVec_basis1]
      rw [hermForm_C5_mulVec]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one]
    rw [hform, b5_repr_mul_pi5_inv_zero] at h
    exact h
  have h00 : ‖b5.repr (β 0) 0‖ ≤ 1 := by
    have h := integral_two_hermForm_real M hM hy hpiw0
    have hpiw0_eq : C5.mulVec ![0, pi5] = piOE • w0 := by
      ext i
      fin_cases i <;> simp [C5, w0, piOE, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, oe5_smul_eq] <;> ring
    have hform : hermForm sigma5 2 y (piOE • w0) = -(β 0) := by
      conv_lhs => rw [← hy_eq, ← hpiw0_eq]
      rw [hermForm_C5_mulVec]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sigma5_pi5]
      field_simp [pi5_ne_zero]
    rw [hform, map_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg] at h
    exact h
  refine ⟨?_, ?_⟩ <;> rw [e5_integral_iff]
  · exact ⟨h00, h01⟩
  · exact ⟨h10, h11⟩

private noncomputable def rMat : UnitaryMat sigma5 2 where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  mul_inv := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_mul := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  preserves_form := by
    intro u v
    simp [hermForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_neg, map_one]

private lemma unitaryMat_ext {g h : UnitaryMat sigma5 2}
    (h1 : g.val = h.val) (h2 : g.inv = h.inv) : g = h := by
  cases g; cases h; cases h1; cases h2; rfl

private lemma rMat_inv : rMat⁻¹ = rMat := by
  apply unitaryMat_ext <;> rfl

private lemma rMat_sq : rMat * rMat = 1 := by
  apply unitaryMat_ext <;> ext a b
  · change (rMat.val * rMat.val) a b = (1 : Matrix (Fin 2) (Fin 2) E5) a b
    fin_cases a <;> fin_cases b <;> simp [rMat, Matrix.mul_apply, Fin.sum_univ_two]
  · change (rMat.inv * rMat.inv) a b = (1 : Matrix (Fin 2) (Fin 2) E5) a b
    fin_cases a <;> fin_cases b <;> simp [rMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rMat_mem_K : rMat ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) := by
  intro x hx
  rw [mem_L5_iff] at hx
  have hval0 : rMat.val.mulVec x 0 = x 0 := by
    simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hval1 : rMat.val.mulVec x 1 = -x 1 := by
    simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinv_eq : (rMat⁻¹).val = rMat.val := by rw [rMat_inv]
  refine ⟨?_, ?_⟩ <;> rw [mem_L5_iff]
  · rw [hval0, hval1]
    exact ⟨hx.1, (integralClosure ℤ_[5] E5).neg_mem hx.2⟩
  · rw [hinv_eq, hval0, hval1]
    exact ⟨hx.1, (integralClosure ℤ_[5] E5).neg_mem hx.2⟩

private lemma rMat_not_mem_K' : rMat ∉ stabilizer sigma5 2 L5' := by
  intro hr
  have hv0 : v0 ∈ L5' := Submodule.subset_span (Set.mem_insert _ _)
  have hrv : rMat.val.mulVec v0 ∈ L5' := (hr v0 hv0).1
  rw [mem_L5'_iff] at hrv
  have hcoord : C5_inv.mulVec (rMat.val.mulVec v0) 1 = 2 * pi5⁻¹ := by
    simp only [C5_inv, rMat, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have hsq : iE ^ 2 = -1 := iE_sq
    calc 1 * (1 * pi5⁻¹ + 0 * (iE * pi5⁻¹)) + iE * (0 * pi5⁻¹ + -1 * (iE * pi5⁻¹))
        = (1 - iE ^ 2) * pi5⁻¹ := by ring
      _ = 2 * pi5⁻¹ := by rw [hsq]; ring
  rw [hcoord] at hrv
  exact two_div_five_not_mem_OE5 hrv.2

private lemma stabilizers_ne :
    stabilizer sigma5 2 (stdLattice 5 E5 2) ≠ stabilizer sigma5 2 L5' := by
  intro heq
  apply rMat_not_mem_K'
  rw [← heq]
  exact rMat_mem_K

private lemma mem_K_iff (g : UnitaryMat sigma5 2) :
    g ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) ↔
      ∀ a b : Fin 2, g.val a b ∈ integralClosure ℤ_[5] E5 ∧
        g.inv a b ∈ integralClosure ℤ_[5] E5 := by
  constructor
  · intro hg a b
    have hb : Pi.single b (1 : E5) ∈ stdLattice 5 E5 2 := Submodule.subset_span ⟨b, rfl⟩
    have h1 := (mem_L5_iff _).mp (hg _ hb).1
    have h2 := (mem_L5_iff _).mp (hg _ hb).2
    have hv : ∀ i : Fin 2, g.val.mulVec (Pi.single b (1 : E5)) i = g.val i b := by
      intro i
      fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hi : ∀ i : Fin 2, (g⁻¹).val.mulVec (Pi.single b (1 : E5)) i = g.inv i b := by
      intro i
      change (g.inv.mulVec (Pi.single b (1 : E5))) i = g.inv i b
      fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a
    · exact ⟨hv 0 ▸ h1.1, hi 0 ▸ h2.1⟩
    · exact ⟨hv 1 ▸ h1.2, hi 1 ▸ h2.2⟩
  · intro h x hx
    rw [mem_L5_iff] at hx
    let O := integralClosure ℤ_[5] E5
    have hmul : ∀ (A : Matrix (Fin 2) (Fin 2) E5),
        (∀ a b, A a b ∈ O) → A.mulVec x 0 ∈ O ∧ A.mulVec x 1 ∈ O := by
      intro A hA
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨O.add_mem (O.mul_mem (hA 0 0) hx.1) (O.mul_mem (hA 0 1) hx.2),
        O.add_mem (O.mul_mem (hA 1 0) hx.1) (O.mul_mem (hA 1 1) hx.2)⟩
    refine ⟨?_, ?_⟩
    · rw [mem_L5_iff]
      exact hmul g.val (fun a b => (h a b).1)
    · rw [mem_L5_iff]
      change g.inv.mulVec x 0 ∈ O ∧ g.inv.mulVec x 1 ∈ O
      exact hmul g.inv (fun a b => (h a b).2)

private lemma mem_K'_iff (g : UnitaryMat sigma5 2) :
    g ∈ stabilizer sigma5 2 L5' ↔
      ∀ a b : Fin 2, (C5_inv * g.val * C5) a b ∈ integralClosure ℤ_[5] E5 ∧
        (C5_inv * g.inv * C5) a b ∈ integralClosure ℤ_[5] E5 := by
  let O := integralClosure ℤ_[5] E5
  constructor
  · intro hg a b
    have hb : C5.mulVec (Pi.single b (1 : E5)) ∈ L5' := by
      fin_cases b
      · change C5.mulVec ![1, 0] ∈ L5'
        rw [C5_mulVec_basis0]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · change C5.mulVec ![0, 1] ∈ L5'
        rw [C5_mulVec_basis1]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have h1 := (mem_L5'_iff _).mp (hg _ hb).1
    have h2 := (mem_L5'_iff _).mp (hg _ hb).2
    have hcol : ∀ (A : Matrix (Fin 2) (Fin 2) E5) (i : Fin 2),
        (C5_inv.mulVec (A.mulVec (C5.mulVec (Pi.single b (1 : E5))))) i =
          (C5_inv * A * C5) i b := by
      intro A i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a
    · exact ⟨hcol g.val 0 ▸ h1.1, hcol g.inv 0 ▸ h2.1⟩
    · exact ⟨hcol g.val 1 ▸ h1.2, hcol g.inv 1 ▸ h2.2⟩
  · intro h x hx
    rw [mem_L5'_iff] at hx
    let β := C5_inv.mulVec x
    have hx_eq : C5.mulVec β = x := by
      dsimp [β]
      rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
    have hstep : ∀ (A : Matrix (Fin 2) (Fin 2) E5), (∀ a b, (C5_inv * A * C5) a b ∈ O) →
        C5_inv.mulVec (A.mulVec x) 0 ∈ O ∧ C5_inv.mulVec (A.mulVec x) 1 ∈ O := by
      intro A hA
      have heq : C5_inv.mulVec (A.mulVec x) = (C5_inv * A * C5).mulVec β := by
        conv_lhs => rw [← hx_eq]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [heq]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨O.add_mem (O.mul_mem (hA 0 0) hx.1) (O.mul_mem (hA 0 1) hx.2),
        O.add_mem (O.mul_mem (hA 1 0) hx.1) (O.mul_mem (hA 1 1) hx.2)⟩
    refine ⟨?_, ?_⟩ <;> rw [mem_L5'_iff]
    · exact hstep g.val (fun a b => (h a b).1)
    · change C5_inv.mulVec (g.inv.mulVec x) 0 ∈ O ∧ C5_inv.mulVec (g.inv.mulVec x) 1 ∈ O
      exact hstep g.inv (fun a b => (h a b).2)

private lemma K_mul_mem {g h : UnitaryMat sigma5 2}
    (hg : g ∈ stabilizer sigma5 2 (stdLattice 5 E5 2))
    (hh : h ∈ stabilizer sigma5 2 (stdLattice 5 E5 2)) :
    g * h ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) := by
  intro x hx
  have hx1 : h.val.mulVec x ∈ stdLattice 5 E5 2 := (hh x hx).1
  have hx2 : (g⁻¹).val.mulVec x ∈ stdLattice 5 E5 2 := (hg x hx).2
  refine ⟨?_, ?_⟩
  · change (g.val * h.val).mulVec x ∈ stdLattice 5 E5 2
    rw [← Matrix.mulVec_mulVec]
    exact (hg _ hx1).1
  · change (h.inv * g.inv).mulVec x ∈ stdLattice 5 E5 2
    rw [← Matrix.mulVec_mulVec]
    exact (hh _ hx2).2

private lemma K_inv_mem {g : UnitaryMat sigma5 2}
    (hg : g ∈ stabilizer sigma5 2 (stdLattice 5 E5 2)) :
    g⁻¹ ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) := by
  intro x hx
  refine ⟨(hg x hx).2, ?_⟩
  simpa [inv_inv] using (hg x hx).1

private lemma K'_mul_mem {g h : UnitaryMat sigma5 2}
    (hg : g ∈ stabilizer sigma5 2 L5') (hh : h ∈ stabilizer sigma5 2 L5') :
    g * h ∈ stabilizer sigma5 2 L5' := by
  intro x hx
  refine ⟨?_, ?_⟩
  · change (g.val * h.val).mulVec x ∈ L5'
    rw [← Matrix.mulVec_mulVec]
    exact (hg _ (hh x hx).1).1
  · change (h.inv * g.inv).mulVec x ∈ L5'
    rw [← Matrix.mulVec_mulVec]
    exact (hh _ (hg x hx).2).2

private lemma one_mem_K : (1 : UnitaryMat sigma5 2) ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) := by
  rw [mem_K_iff]
  intro a b
  change (1 : Matrix (Fin 2) (Fin 2) E5) a b ∈ integralClosure ℤ_[5] E5 ∧
    (1 : Matrix (Fin 2) (Fin 2) E5) a b ∈ integralClosure ℤ_[5] E5
  fin_cases a <;> fin_cases b <;>
    simp [(integralClosure ℤ_[5] E5).zero_mem, (integralClosure ℤ_[5] E5).one_mem]

private lemma one_mem_K' : (1 : UnitaryMat sigma5 2) ∈ stabilizer sigma5 2 L5' := by
  rw [mem_K'_iff]
  intro a b
  have h1 : C5_inv * (1 : UnitaryMat sigma5 2).val * C5 = 1 := by
    change C5_inv * 1 * C5 = 1
    rw [Matrix.mul_one, C5_inv_mul]
  have h2 : C5_inv * (1 : UnitaryMat sigma5 2).inv * C5 = 1 := by
    change C5_inv * 1 * C5 = 1
    rw [Matrix.mul_one, C5_inv_mul]
  rw [h1, h2]
  fin_cases a <;> fin_cases b <;>
    simp [(integralClosure ℤ_[5] E5).zero_mem, (integralClosure ℤ_[5] E5).one_mem]

private lemma mem_K'_of_map_le (h : UnitaryMat sigma5 2)
    (hle : ∀ x ∈ L5', h.val.mulVec x ∈ L5') : h ∈ stabilizer sigma5 2 L5' := by
  let M : Submodule (integralClosure ℤ_[5] E5) (Fin 2 → E5) :=
    { carrier := { y | h.val.mulVec y ∈ L5' }
      add_mem' := fun {a b} ha hb => by
        change h.val.mulVec (a + b) ∈ L5'
        rw [Matrix.mulVec_add]
        exact L5'.add_mem ha hb
      zero_mem' := by
        change h.val.mulVec 0 ∈ L5'
        rw [Matrix.mulVec_zero]
        exact L5'.zero_mem
      smul_mem' := fun c {a} ha => by
        change h.val.mulVec (c • a) ∈ L5'
        have hsm : h.val.mulVec (c • a) = c • h.val.mulVec a := by
          ext i
          change h.val.mulVec (c.1 • a) i = c.1 * h.val.mulVec a i
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hsm]
        exact L5'.smul_mem c ha }
  have hLM : L5' ≤ M := hle
  have hFG : M.FG := by
    refine ⟨{h.inv.mulVec v0, h.inv.mulVec w0}, ?_⟩
    apply le_antisymm
    · rw [Finset.coe_insert, Finset.coe_singleton, Submodule.span_le]
      rintro y (rfl | rfl)
      · change h.val.mulVec (h.inv.mulVec v0) ∈ L5'
        rw [Matrix.mulVec_mulVec, h.mul_inv, Matrix.one_mulVec]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · change h.val.mulVec (h.inv.mulVec w0) ∈ L5'
        rw [Matrix.mulVec_mulVec, h.mul_inv, Matrix.one_mulVec]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · intro y hy
      have hy' : h.val.mulVec y ∈ L5' := hy
      let α := C5_inv.mulVec (h.val.mulVec y)
      have hα := (mem_L5'_iff _).mp hy'
      let c0 : integralClosure ℤ_[5] E5 := ⟨α 0, hα.1⟩
      let c1 : integralClosure ℤ_[5] E5 := ⟨α 1, hα.2⟩
      have hlin : h.val.mulVec y = c0 • v0 + c1 • w0 := by
        have hcc : C5.mulVec α = h.val.mulVec y := by
          change C5.mulVec (C5_inv.mulVec (h.val.mulVec y)) = _
          rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
        conv_lhs => rw [← hcc]
        ext i
        fin_cases i <;> simp [C5, v0, w0, c0, c1, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          oe5_smul_eq] <;> ring
      have hy_eq : y = c0 • h.inv.mulVec v0 + c1 • h.inv.mulVec w0 := by
        have hinv : y = h.inv.mulVec (h.val.mulVec y) := by
          rw [Matrix.mulVec_mulVec, h.inv_mul, Matrix.one_mulVec]
        rw [hinv, hlin, Matrix.mulVec_add]
        congr 1 <;> ext i <;>
          (change h.inv.mulVec ((_ : E5) • _) i = (_ : E5) * h.inv.mulVec _ i
           rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])
      rw [hy_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hspan : Submodule.span E5 (M : Set (Fin 2 → E5)) = ⊤ := by
    rw [eq_top_iff, ← L5'_isFullLattice.2]
    exact Submodule.span_mono hLM
  have hMint : IsHermitianIntegralLattice 5 ℚ_[5] E5 sigma5 2 M := by
    refine ⟨⟨hFG, hspan⟩, ?_⟩
    intro y hy
    rcases L5'_isHermitianIntegral.2 (h.val.mulVec y) hy with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [ha, h.preserves_form y y]
  have hMeq : M = L5' := L5'_isMaximalIntegral.2 M hLM hMint
  intro x hx
  refine ⟨hle x hx, ?_⟩
  have hinv_mem : (h⁻¹).val.mulVec x ∈ M := by
    change h.val.mulVec (h.inv.mulVec x) ∈ L5'
    rw [Matrix.mulVec_mulVec, h.mul_inv, Matrix.one_mulVec]
    exact hx
  rw [hMeq] at hinv_mem
  exact hinv_mem

private lemma padic5_norm_dichotomy (x : ℚ_[5]) : ‖x‖ ≤ 1 / 5 ∨ 1 ≤ ‖x‖ := by
  by_cases hx : x = 0
  · left; rw [hx, norm_zero]; norm_num
  · rcases padic_norm_le_one_or_five_le x⁻¹ with h | h
    · right
      rw [norm_inv, inv_le_one_iff₀] at h
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact h.resolve_left (not_le_of_gt hpos)
    · left
      rw [norm_inv] at h
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [le_inv_comm₀ (by norm_num) hpos] at h
      simpa [one_div] using h

private lemma K_subset_index_two :
    stabilizer sigma5 2 (stdLattice 5 E5 2) ⊆
      (stabilizer sigma5 2 (stdLattice 5 E5 2) ∩ stabilizer sigma5 2 L5') ∪
        (fun g => rMat * g) ''
          (stabilizer sigma5 2 (stdLattice 5 E5 2) ∩ stabilizer sigma5 2 L5') := by
  intro g hg
  have hw_le : ∀ h : UnitaryMat sigma5 2,
      h ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) → h.val.mulVec w0 ∈ L5' := by
    intro h hh
    have hw_L5 : w0 ∈ stdLattice 5 E5 2 := by
      rw [mem_L5_iff]
      exact ⟨half_E5_mem_OE5, (integralClosure ℤ_[5] E5).mul_mem
        ((integralClosure ℤ_[5] E5).neg_mem iE_mem_OE5) half_E5_mem_OE5⟩
    exact L5_le_L5' (hh w0 hw_L5).1
  let u : Fin 2 → E5 := ![1, iE]
  have hu_L5 : u ∈ stdLattice 5 E5 2 := by
    rw [mem_L5_iff]
    exact ⟨(integralClosure ℤ_[5] E5).one_mem, iE_mem_OE5⟩
  let v' := g.val.mulVec u
  have hv'_L5 : v' ∈ stdLattice 5 E5 2 := (hg u hu_L5).1
  have hv'_mem := (mem_L5_iff v').mp hv'_L5
  have hv'0 : ‖b5.repr (v' 0) 0‖ ≤ 1 ∧ ‖b5.repr (v' 0) 1‖ ≤ 1 := by
    have h := hv'_mem.1; rwa [← e5_integral_iff]
  have hv'1 : ‖b5.repr (v' 1) 0‖ ≤ 1 ∧ ‖b5.repr (v' 1) 1‖ ≤ 1 := by
    have h := hv'_mem.2; rwa [← e5_integral_iff]
  let a0 := b5.repr (v' 0) 0
  let a1 := b5.repr (v' 0) 1
  let b0 := b5.repr (v' 1) 0
  let b1 := b5.repr (v' 1) 1
  have hform0 : hermForm sigma5 2 v' v' = 0 := by
    dsimp [v']
    rw [g.preserves_form u u]
    simp only [hermForm, Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, map_one, one_mul, sigma5_iE]
    calc 1 + iE * iE = 1 + iE ^ 2 := by ring
      _ = 0 := by rw [iE_sq]; ring
  have hnorm_sum : (a0 ^ 2 + b0 ^ 2) = 5 * (a1 ^ 2 + b1 ^ 2) := by
    have hE : algebraMap ℚ_[5] E5 (a0 ^ 2 - 5 * a1 ^ 2 + (b0 ^ 2 - 5 * b1 ^ 2)) = 0 := by
      have h5 : algebraMap ℚ_[5] E5 (5 : ℚ_[5]) = pi5 * pi5 := by
        simpa [← pow_two, pi5_sq] using map_ofNat (algebraMap ℚ_[5] E5) 5
      have hv0_eq : v' 0 = algebraMap ℚ_[5] E5 a0 + algebraMap ℚ_[5] E5 a1 * pi5 := E5_eq_mk _
      have hv1_eq : v' 1 = algebraMap ℚ_[5] E5 b0 + algebraMap ℚ_[5] E5 b1 * pi5 := E5_eq_mk _
      have hsq : ∀ (c0 c1 : ℚ_[5]),
          (algebraMap ℚ_[5] E5 c0 + algebraMap ℚ_[5] E5 c1 * pi5) *
            sigma5 (algebraMap ℚ_[5] E5 c0 + algebraMap ℚ_[5] E5 c1 * pi5) =
          algebraMap ℚ_[5] E5 (c0 ^ 2 - 5 * c1 ^ 2) := by
        intro c0 c1
        rw [sigma5_eq, map_sub, map_mul, map_pow, map_pow, h5]
        ring
      have hsum : hermForm sigma5 2 v' v' =
          algebraMap ℚ_[5] E5 (a0 ^ 2 - 5 * a1 ^ 2 + (b0 ^ 2 - 5 * b1 ^ 2)) := by
        simp only [hermForm, Fin.sum_univ_two, Fin.isValue]
        rw [hv0_eq, hv1_eq, hsq a0 a1, hsq b0 b1, map_add]
      rw [← hsum, hform0]
    have hq : a0 ^ 2 - 5 * a1 ^ 2 + (b0 ^ 2 - 5 * b1 ^ 2) = 0 := by
      apply (algebraMap ℚ_[5] E5).injective
      rw [map_zero]
      exact hE
    linear_combination hq
  let zp : ℚ_[5] := a0 + i0 * b0
  let zm : ℚ_[5] := a0 - i0 * b0
  have hprod : zp * zm = 5 * (a1 ^ 2 + b1 ^ 2) := by
    calc zp * zm = a0 ^ 2 - i0 ^ 2 * b0 ^ 2 := by ring
      _ = a0 ^ 2 + b0 ^ 2 := by rw [i0_sq]; ring
      _ = 5 * (a1 ^ 2 + b1 ^ 2) := hnorm_sum
  have hzp_le : ‖zp‖ ≤ 1 := by
    rw [← padic_norm_lt_five_iff]
    have hle : ‖zp‖ ≤ ‖a0‖ + ‖i0‖ * ‖b0‖ := by
      simpa [zp, norm_mul] using norm_add_le a0 (i0 * b0)
    have hmul : ‖i0‖ * ‖b0‖ ≤ 1 := mul_le_one₀ i0_norm_le_one (norm_nonneg _) hv'1.1
    linarith [hv'0.1]
  have hzm_le : ‖zm‖ ≤ 1 := by
    rw [← padic_norm_lt_five_iff]
    have hle : ‖zm‖ ≤ ‖a0‖ + ‖i0‖ * ‖b0‖ := by
      simpa [zm, norm_mul] using norm_sub_le a0 (i0 * b0)
    have hmul : ‖i0‖ * ‖b0‖ ≤ 1 := mul_le_one₀ i0_norm_le_one (norm_nonneg _) hv'1.1
    linarith [hv'0.1]
  have hprod_le : ‖zp * zm‖ ≤ 1 / 5 := by
    rw [hprod, norm_mul, norm_five_padic]
    have hsq1 : ‖a1 ^ 2‖ ≤ 1 := by
      rw [norm_pow]; nlinarith [hv'0.2, norm_nonneg a1]
    have hsq2 : ‖b1 ^ 2‖ ≤ 1 := by
      rw [norm_pow]; nlinarith [hv'1.2, norm_nonneg b1]
    have hsum_le : ‖a1 ^ 2 + b1 ^ 2‖ ≤ 1 := by
      rw [← padic_norm_lt_five_iff]
      linarith [norm_add_le (a1 ^ 2) (b1 ^ 2)]
    nlinarith
  have hcases : ‖zp‖ ≤ 1 / 5 ∨ ‖zm‖ ≤ 1 / 5 := by
    rcases padic5_norm_dichotomy zp with hp | hp
    · exact Or.inl hp
    · rcases padic5_norm_dichotomy zm with hm | hm
      · exact Or.inr hm
      · exfalso
        have h1 : 1 ≤ ‖zp‖ * ‖zm‖ := by nlinarith
        rw [← norm_mul] at h1
        linarith
  have hmap_of_r : ∀ (h : UnitaryMat sigma5 2),
      h ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) →
      ‖b5.repr (h.val.mulVec u 0 + iE * h.val.mulVec u 1) 0‖ ≤ 1 / 5 →
      ‖b5.repr (h.val.mulVec u 0 + iE * h.val.mulVec u 1) 1‖ ≤ 1 →
      h ∈ stabilizer sigma5 2 L5' := by
    intro h hh hb0 hb1
    refine mem_K'_of_map_le h ?_
    intro x hx
    rw [mem_L5'_iff] at hx
    let α := C5_inv.mulVec x
    have hx_eq : x = α 0 • v0 + α 1 • w0 := by
      have hcc : C5.mulVec α = x := by
        change C5.mulVec (C5_inv.mulVec x) = x
        rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
      conv_lhs => rw [← hcc]
      ext i; fin_cases i <;> simp [C5, v0, w0, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have hv0_mem : h.val.mulVec v0 ∈ L5' := by
      rw [mem_L5'_iff]
      have hvu_L5 : h.val.mulVec u ∈ stdLattice 5 E5 2 := (hh u hu_L5).1
      have hv_parts := (mem_L5_iff _).mp hvu_L5
      have hv0_pi : v0 = pi5⁻¹ • u := by
        ext i; fin_cases i <;> simp [v0, u]; ring
      have hmul_eq : h.val.mulVec v0 = pi5⁻¹ • h.val.mulVec u := by
        rw [hv0_pi, Matrix.mulVec_smul]
      have hc0 : C5_inv.mulVec (h.val.mulVec v0) 0 =
          (h.val.mulVec u 0 - iE * h.val.mulVec u 1) * (2 : E5)⁻¹ := by
        rw [hmul_eq]
        simp only [C5_inv, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [pi5_ne_zero]
        ring
      have hc1 : C5_inv.mulVec (h.val.mulVec v0) 1 =
          (h.val.mulVec u 0 + iE * h.val.mulVec u 1) * pi5⁻¹ := by
        rw [hmul_eq]
        simp only [C5_inv, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      let O := integralClosure ℤ_[5] E5
      refine ⟨?_, ?_⟩
      · rw [hc0]
        exact O.mul_mem (O.sub_mem hv_parts.1 (O.mul_mem iE_mem_OE5 hv_parts.2)) half_E5_mem_OE5
      · rw [hc1]
        exact mul_pi5_inv_mem_OE5_of hb0 hb1
    have hw0_mem : h.val.mulVec w0 ∈ L5' := hw_le h hh
    have hsmul : ∀ (c : E5) (z : Fin 2 → E5),
        c ∈ integralClosure ℤ_[5] E5 → z ∈ L5' → c • z ∈ L5' := by
      intro c z hc hz
      change (⟨c, hc⟩ : integralClosure ℤ_[5] E5) • z ∈ L5'
      exact L5'.smul_mem ⟨c, hc⟩ hz
    rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact L5'.add_mem (hsmul _ _ hx.1 hv0_mem) (hsmul _ _ hx.2 hw0_mem)
  have hsum_repr : ∀ (z0 z1 : E5),
      b5.repr (z0 + iE * z1) 0 = b5.repr z0 0 + i0 * b5.repr z1 0 ∧
      b5.repr (z0 + iE * z1) 1 = b5.repr z0 1 + i0 * b5.repr z1 1 := by
    intro z0 z1
    have halg : z0 + iE * z1 =
        algebraMap ℚ_[5] E5 (b5.repr z0 0 + i0 * b5.repr z1 0) +
          algebraMap ℚ_[5] E5 (b5.repr z0 1 + i0 * b5.repr z1 1) * pi5 := by
      conv_lhs => rw [E5_eq_mk z0, E5_eq_mk z1]
      simp only [iE, map_add, map_mul]
      ring
    rw [halg, b5_repr_mk_zero, b5_repr_mk_one]
    exact ⟨rfl, rfl⟩
  rcases hcases with hzp | hzm
  · left
    refine ⟨hg, hmap_of_r g hg ?_ ?_⟩
    · have h0 := (hsum_repr (v' 0) (v' 1)).1
      rw [h0]
      exact hzp
    · have h1 := (hsum_repr (v' 0) (v' 1)).2
      rw [h1, ← padic_norm_lt_five_iff]
      have hle : ‖a1 + i0 * b1‖ ≤ ‖a1‖ + ‖i0‖ * ‖b1‖ := by
        simpa [norm_mul] using norm_add_le a1 (i0 * b1)
      have hmul : ‖i0‖ * ‖b1‖ ≤ 1 := mul_le_one₀ i0_norm_le_one (norm_nonneg _) hv'1.2
      linarith [hv'0.2]
  · right
    refine ⟨rMat * g, ⟨K_mul_mem rMat_mem_K hg, ?_⟩, ?_⟩
    · refine hmap_of_r (rMat * g) (K_mul_mem rMat_mem_K hg) ?_ ?_
      · have hru0 : (rMat * g).val.mulVec u 0 = v' 0 := by
          change (rMat.val * g.val).mulVec u 0 = v' 0
          rw [← Matrix.mulVec_mulVec]
          simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v']
        have hru1 : (rMat * g).val.mulVec u 1 = -(v' 1) := by
          change (rMat.val * g.val).mulVec u 1 = -(v' 1)
          rw [← Matrix.mulVec_mulVec]
          simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v']
        have h0 := (hsum_repr (v' 0) (-(v' 1))).1
        rw [hru0, hru1, h0, map_neg, Finsupp.coe_neg, Pi.neg_apply]
        have hzm_eq : b5.repr (v' 0) 0 + i0 * -b5.repr (v' 1) 0 = zm := by
          dsimp [zm, a0, b0]; ring
        rw [hzm_eq]
        exact hzm
      · have hru0 : (rMat * g).val.mulVec u 0 = v' 0 := by
          change (rMat.val * g.val).mulVec u 0 = v' 0
          rw [← Matrix.mulVec_mulVec]
          simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v']
        have hru1 : (rMat * g).val.mulVec u 1 = -(v' 1) := by
          change (rMat.val * g.val).mulVec u 1 = -(v' 1)
          rw [← Matrix.mulVec_mulVec]
          simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v']
        have h1 := (hsum_repr (v' 0) (-(v' 1))).2
        rw [hru0, hru1, h1, map_neg, Finsupp.coe_neg, Pi.neg_apply, ← padic_norm_lt_five_iff]
        have hle : ‖a1 + i0 * (-b1)‖ ≤ ‖a1‖ + ‖i0‖ * ‖-b1‖ := by
          simpa [norm_mul] using norm_add_le a1 (i0 * (-b1))
        have hmul : ‖i0‖ * ‖-b1‖ ≤ 1 := by
          rw [norm_neg]; exact mul_le_one₀ i0_norm_le_one (norm_nonneg _) hv'1.2
        linarith [hv'0.2]
    · dsimp only
      rw [← mul_assoc, rMat_sq, one_mul]

private lemma conj_C5_mul (A B : Matrix (Fin 2) (Fin 2) E5) :
    (C5 * A * C5_inv) * (C5 * B * C5_inv) = C5 * (A * B) * C5_inv := by
  calc (C5 * A * C5_inv) * (C5 * B * C5_inv)
      = C5 * A * (C5_inv * C5) * B * C5_inv := by simp only [Matrix.mul_assoc]
    _ = C5 * (A * B) * C5_inv := by rw [C5_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_C5_mulVec (A : Matrix (Fin 2) (Fin 2) E5) (α : Fin 2 → E5) :
    (C5 * A * C5_inv).mulVec (C5.mulVec α) = C5.mulVec (A.mulVec α) := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [C5_inv_mul, Matrix.mul_one]
  exact (Matrix.mulVec_mulVec _ _ _).symm

private noncomputable def sMat (k : Fin 5) : UnitaryMat sigma5 2 where
  val := C5 * !![(1 : E5), (k : E5); 0, 1] * C5_inv
  inv := C5 * !![(1 : E5), -(k : E5); 0, 1] * C5_inv
  mul_inv := by
    rw [conj_C5_mul]
    have hmid : !![(1 : E5), (k : E5); 0, 1] * !![(1 : E5), -(k : E5); 0, 1] = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmid, Matrix.mul_one, C5_mul_inv]
  inv_mul := by
    rw [conj_C5_mul]
    have hmid : !![(1 : E5), -(k : E5); 0, 1] * !![(1 : E5), (k : E5); 0, 1] = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmid, Matrix.mul_one, C5_mul_inv]
  preserves_form := by
    intro u v
    let α := C5_inv.mulVec u
    let β := C5_inv.mulVec v
    have hu : C5.mulVec α = u := by
      change C5.mulVec (C5_inv.mulVec u) = u
      rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
    have hv : C5.mulVec β = v := by
      change C5.mulVec (C5_inv.mulVec v) = v
      rw [Matrix.mulVec_mulVec, C5_mul_inv, Matrix.one_mulVec]
    let U : Matrix (Fin 2) (Fin 2) E5 := !![(1 : E5), (k : E5); 0, 1]
    have hsu : (C5 * U * C5_inv).mulVec u = C5.mulVec (U.mulVec α) := by
      conv_lhs => rw [← hu]
      exact conj_C5_mulVec U α
    have hsv : (C5 * U * C5_inv).mulVec v = C5.mulVec (U.mulVec β) := by
      conv_lhs => rw [← hv]
      exact conj_C5_mulVec U β
    rw [hsu, hsv, hermForm_C5_mulVec]
    conv_rhs => rw [← hu, ← hv, hermForm_C5_mulVec]
    have hσk : sigma5 ((k : ℕ) : E5) = ((k : ℕ) : E5) := map_natCast sigma5 k
    simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, map_add, map_mul, map_zero,
      map_one, hσk]
    ring

private lemma sMat_mem_K' (k : Fin 5) : sMat k ∈ stabilizer sigma5 2 L5' := by
  rw [mem_K'_iff]
  intro a b
  have h1 : C5_inv * (sMat k).val * C5 = !![(1 : E5), (k : E5); 0, 1] := by
    change C5_inv * (C5 * !![(1 : E5), (k : E5); 0, 1] * C5_inv) * C5 = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C5_inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, C5_inv_mul, Matrix.mul_one]
  have h2 : C5_inv * (sMat k).inv * C5 = !![(1 : E5), -(k : E5); 0, 1] := by
    change C5_inv * (C5 * !![(1 : E5), -(k : E5); 0, 1] * C5_inv) * C5 = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C5_inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, C5_inv_mul, Matrix.mul_one]
  rw [h1, h2]
  let O := integralClosure ℤ_[5] E5
  have hk : ((k : ℕ) : E5) ∈ O := O.natCast_mem k
  fin_cases a <;> fin_cases b
  · exact ⟨O.one_mem, O.one_mem⟩
  · exact ⟨hk, O.neg_mem hk⟩
  · exact ⟨O.zero_mem, O.zero_mem⟩
  · exact ⟨O.one_mem, O.one_mem⟩

private lemma padic5_int_norm_not_le_inv5 (d : ℤ) (hd0 : d ≠ 0) (hd1 : -4 ≤ d) (hd2 : d ≤ 4) :
    ¬ ‖(d : ℚ_[5])‖ ≤ 1 / 5 := by
  have helper : ∀ (x : ℚ_[5]) (u v : ℤ), (u : ℚ_[5]) * x - 5 * (v : ℚ_[5]) = 1 →
      (4 / 5 : ℝ) ≤ ‖x‖ := by
    intro x u v huv
    have h1 : (1 : ℝ) ≤ ‖(u : ℚ_[5]) * x - 5 * (v : ℚ_[5])‖ := by rw [huv, norm_one]
    have h5v : ‖(5 : ℚ_[5]) * (v : ℚ_[5])‖ ≤ 1 / 5 := by
      rw [norm_mul, norm_five_padic]
      nlinarith [padic_intCast_norm_le_one v]
    have htri : ‖(u : ℚ_[5]) * x - 5 * (v : ℚ_[5])‖ ≤
        ‖(u : ℚ_[5])‖ * ‖x‖ + ‖(5 : ℚ_[5]) * (v : ℚ_[5])‖ := by
      rw [← norm_mul]
      exact norm_sub_le _ _
    have hu : ‖(u : ℚ_[5])‖ * ‖x‖ ≤ ‖x‖ := by
      simpa using mul_le_mul_of_nonneg_right (padic_intCast_norm_le_one u) (norm_nonneg x)
    linarith
  have hge : (4 / 5 : ℝ) ≤ ‖(d : ℚ_[5])‖ := by
    interval_cases d
    · exact helper (-4) (-4) 3 (by norm_num)
    · exact helper (-3) (-2) 1 (by norm_num)
    · exact helper (-2) (-3) 1 (by norm_num)
    · exact helper (-1) (-1) 0 (by norm_num)
    · exact absurd rfl hd0
    · exact helper 1 1 0 (by norm_num)
    · exact helper 2 3 1 (by norm_num)
    · exact helper 3 2 1 (by norm_num)
    · exact helper 4 4 3 (by norm_num)
  linarith

private lemma sMat_coset_disjoint {k1 k2 : Fin 5} (hne : k1 ≠ k2) :
    Disjoint
      ((fun g => sMat k1 * g) '' (stabilizer sigma5 2 (stdLattice 5 E5 2) ∩ stabilizer sigma5 2 L5'))
      ((fun g => sMat k2 * g) '' (stabilizer sigma5 2 (stdLattice 5 E5 2) ∩ stabilizer sigma5 2 L5')) := by
  rw [Set.disjoint_left]
  rintro x ⟨g1, hg1, rfl⟩ ⟨g2, hg2, heq⟩
  have hdiff : (sMat k2)⁻¹ * sMat k1 ∈ stabilizer sigma5 2 (stdLattice 5 E5 2) := by
    have heq' : sMat k2 * g2 = sMat k1 * g1 := heq
    have hmul_eq : (sMat k2)⁻¹ * sMat k1 = g2 * g1⁻¹ := by
      calc (sMat k2)⁻¹ * sMat k1 = (sMat k2)⁻¹ * (sMat k1 * g1) * g1⁻¹ := by group
        _ = (sMat k2)⁻¹ * (sMat k2 * g2) * g1⁻¹ := by rw [← heq']
        _ = g2 * g1⁻¹ := by group
    rw [hmul_eq]
    exact K_mul_mem hg2.1 (K_inv_mem hg1.1)
  have he1 : Pi.single 0 (1 : E5) ∈ stdLattice 5 E5 2 := Submodule.subset_span ⟨0, rfl⟩
  have hmem0 := ((mem_L5_iff _).mp (hdiff (Pi.single 0 (1 : E5)) he1).1).1
  let d : ℤ := (k1 : ℤ) - (k2 : ℤ)
  have hval : (((sMat k2)⁻¹ * sMat k1).val.mulVec (Pi.single 0 (1 : E5))) 0 =
      1 + (d : E5) * pi5⁻¹ := by
    change ((sMat k2).inv * (sMat k1).val).mulVec (Pi.single 0 (1 : E5)) 0 = _
    have hmat : (sMat k2).inv * (sMat k1).val = C5 * !![(1 : E5), (d : E5); 0, 1] * C5_inv := by
      change (C5 * !![(1 : E5), -((k2 : ℕ) : E5); 0, 1] * C5_inv) *
          (C5 * !![(1 : E5), ((k1 : ℕ) : E5); 0, 1] * C5_inv) = _
      rw [conj_C5_mul]
      have hmid : !![(1 : E5), -((k2 : ℕ) : E5); 0, 1] * !![(1 : E5), ((k1 : ℕ) : E5); 0, 1] =
          !![(1 : E5), (d : E5); 0, 1] := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [d]; push_cast; ring
      rw [hmid]
    rw [hmat]
    simp only [C5, C5_inv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Pi.single_apply,
      ite_true, one_ne_zero, ite_false, mul_one, mul_zero, add_zero]
    have h2ne : (2 : E5) ≠ 0 := e5_natCast_ne_zero (by norm_num)
    field_simp [pi5_ne_zero, h2ne]
    ring
  rw [hval] at hmem0
  have hd_mem : (d : E5) * pi5⁻¹ ∈ integralClosure ℤ_[5] E5 := by
    have hsub := (integralClosure ℤ_[5] E5).sub_mem hmem0 (integralClosure ℤ_[5] E5).one_mem
    simpa using hsub
  rw [e5_integral_iff] at hd_mem
  have h5 : algebraMap ℚ_[5] E5 (5 : ℚ_[5]) = pi5 * pi5 := by
    simpa [← pow_two, pi5_sq] using map_ofNat (algebraMap ℚ_[5] E5) 5
  have heq_pi : (d : E5) * pi5⁻¹ =
      algebraMap ℚ_[5] E5 0 + algebraMap ℚ_[5] E5 ((d : ℚ_[5]) / 5) * pi5 := by
    rw [map_zero, zero_add, div_eq_mul_inv, map_mul, map_inv₀, h5]
    have hc : (d : E5) = algebraMap ℚ_[5] E5 (d : ℚ_[5]) := (map_intCast (algebraMap ℚ_[5] E5) d).symm
    rw [hc]
    field_simp [pi5_ne_zero]
  rw [heq_pi, b5_repr_mk_one] at hd_mem
  have hnorm_d : ‖(d : ℚ_[5])‖ ≤ 1 / 5 := by
    have h1 := hd_mem.2
    rw [div_eq_mul_inv, norm_mul, norm_inv, norm_five_padic] at h1
    linarith
  have hd0 : d ≠ 0 := by
    intro h0
    apply hne
    exact Fin.ext (by dsimp [d] at h0; omega)
  exact padic5_int_norm_not_le_inv5 d hd0 (by dsimp [d]; omega) (by dsimp [d]; omega) hnorm_d

private def uEmb (g : UnitaryMat sigma5 2) :
    Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 := (g.val, g.inv)

private lemma uEmb_isInducing : Topology.IsInducing uEmb := ⟨rfl⟩

private lemma continuous_mat_mul :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.1 i 0) :=
    (continuous_apply 0).comp ((continuous_apply i).comp continuous_fst)
  have h11 : Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.1 i 1) :=
    (continuous_apply 1).comp ((continuous_apply i).comp continuous_fst)
  have h20 : Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.2 0 j) :=
    (continuous_apply j).comp ((continuous_apply 0).comp continuous_snd)
  have h21 : Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.2 1 j) :=
    (continuous_apply j).comp ((continuous_apply 1).comp continuous_snd)
  exact (h10.mul h20).add (h11.mul h21)

private lemma isClosed_range_uEmb : IsClosed (Set.range uEmb) := by
  have : T2Space E5 := e5_t2
  have : T2Space (Matrix (Fin 2) (Fin 2) E5) := inferInstanceAs (T2Space (Fin 2 → Fin 2 → E5))
  have hrange : Set.range uEmb =
      { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 | p.1 * p.2 = 1 } ∩
      { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 | p.2 * p.1 = 1 } ∩
      ⋂ (u : Fin 2 → E5) (v : Fin 2 → E5),
        { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
          hermForm sigma5 2 (p.1.mulVec u) (p.1.mulVec v) = hermForm sigma5 2 u v } := by
    ext ⟨A, B⟩
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
      exact ⟨⟨g.mul_inv, g.inv_mul⟩, fun u v => g.preserves_form u v⟩
    · rintro ⟨⟨hAB, hBA⟩, hpres⟩
      exact ⟨⟨A, B, hAB, hBA, hpres⟩, rfl⟩
  rw [hrange]
  have h1 : IsClosed { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 | p.1 * p.2 = 1 } :=
    isClosed_eq continuous_mat_mul continuous_const
  have h2 : IsClosed { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 | p.2 * p.1 = 1 } :=
    isClosed_eq (continuous_mat_mul.comp continuous_swap) continuous_const
  have h3 : IsClosed (⋂ (u : Fin 2 → E5) (v : Fin 2 → E5),
      { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
        hermForm sigma5 2 (p.1.mulVec u) (p.1.mulVec v) = hermForm sigma5 2 u v }) := by
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    have ha : ∀ i j : Fin 2,
        Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.1 i j) :=
      fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have hmul : ∀ (w : Fin 2 → E5) (i : Fin 2),
        Continuous (fun p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 => p.1.mulVec w i) := by
      intro w i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((ha i 0).mul continuous_const).add ((ha i 1).mul continuous_const)
    simp only [hermForm, Fin.sum_univ_two]
    exact ((hmul u 0).mul (continuous_sigma5.comp (hmul v 0))).add
      ((hmul u 1).mul (continuous_sigma5.comp (hmul v 1)))
  exact (h1.inter h2).inter h3

private def matPairEquiv :
    (Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5) ≃ₜ ((Fin 2 × Fin 2 × Fin 2) → E5) where
  toFun p k := if k.1 = 0 then p.1 k.2.1 k.2.2 else p.2 k.2.1 k.2.2
  invFun f := (Matrix.of fun i j => f (0, i, j), Matrix.of fun i j => f (1, i, j))
  left_inv p := by ext i j <;> rfl
  right_inv f := by ext ⟨k, i, j⟩; fin_cases k <;> rfl
  continuous_toFun := by
    rw [continuous_pi_iff]
    rintro ⟨k, i, j⟩
    fin_cases k
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun i => continuous_pi fun j => ?_
    · exact continuous_apply (0, i, j)
    · exact continuous_apply (1, i, j)

private lemma isOpen_box_OE5 :
    IsOpen { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
      ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧
        p.2 a b ∈ integralClosure ℤ_[5] E5 } := by
  have heq : { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
      ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧ p.2 a b ∈ integralClosure ℤ_[5] E5 } =
      matPairEquiv ⁻¹' (Set.pi Set.univ fun _ => (integralClosure ℤ_[5] E5 : Set E5)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro h ⟨k, a, b⟩
      fin_cases k
      · exact (h a b).1
      · exact (h a b).2
    · intro h a b
      exact ⟨h (0, a, b), h (1, a, b)⟩
  rw [heq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_OE5).preimage matPairEquiv.continuous

private lemma isCompact_box_OE5 :
    IsCompact { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
      ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧
        p.2 a b ∈ integralClosure ℤ_[5] E5 } := by
  have heq : { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
      ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧ p.2 a b ∈ integralClosure ℤ_[5] E5 } =
      matPairEquiv ⁻¹' (Set.pi Set.univ fun _ => (integralClosure ℤ_[5] E5 : Set E5)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro h ⟨k, a, b⟩
      fin_cases k
      · exact (h a b).1
      · exact (h a b).2
    · intro h a b
      exact ⟨h (0, a, b), h (1, a, b)⟩
  rw [heq, matPairEquiv.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_OE5

private lemma isOpen_K : IsOpen (stabilizer sigma5 2 (stdLattice 5 E5 2)) := by
  have heq : stabilizer sigma5 2 (stdLattice 5 E5 2) =
      uEmb ⁻¹' { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
        ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧
          p.2 a b ∈ integralClosure ℤ_[5] E5 } := by
    ext g
    simp [mem_K_iff, uEmb]
  rw [heq]
  exact isOpen_box_OE5.preimage uEmb_isInducing.continuous

private lemma isCompact_K : IsCompact (stabilizer sigma5 2 (stdLattice 5 E5 2)) := by
  rw [uEmb_isInducing.isCompact_iff]
  have heq : uEmb '' stabilizer sigma5 2 (stdLattice 5 E5 2) =
      { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
        ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧
          p.2 a b ∈ integralClosure ℤ_[5] E5 } ∩ Set.range uEmb := by
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, mem_K_iff, uEmb]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨hg, g, rfl⟩
    · rintro ⟨hp, g, rfl⟩
      exact ⟨g, hp, rfl⟩
  rw [heq]
  exact isCompact_box_OE5.inter_right isClosed_range_uEmb

private lemma isOpen_K' : IsOpen (stabilizer sigma5 2 L5') := by
  let conjFn : UnitaryMat sigma5 2 → Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 :=
    fun g => (C5_inv * g.val * C5, C5_inv * g.inv * C5)
  have hcont : Continuous conjFn := by
    have h1 := continuous_mat_mul.comp ((continuous_mat_mul.comp
      ((continuous_const (y := C5_inv)).prodMk (continuous_fst.comp uEmb_isInducing.continuous))).prodMk
      (continuous_const (y := C5)))
    have h2 := continuous_mat_mul.comp ((continuous_mat_mul.comp
      ((continuous_const (y := C5_inv)).prodMk (continuous_snd.comp uEmb_isInducing.continuous))).prodMk
      (continuous_const (y := C5)))
    exact h1.prodMk h2
  have heq : stabilizer sigma5 2 L5' =
      conjFn ⁻¹' { p : Matrix (Fin 2) (Fin 2) E5 × Matrix (Fin 2) (Fin 2) E5 |
        ∀ a b : Fin 2, p.1 a b ∈ integralClosure ℤ_[5] E5 ∧
          p.2 a b ∈ integralClosure ℤ_[5] E5 } := by
    ext g
    simp [mem_K'_iff, conjFn]
  rw [heq]
  exact isOpen_box_OE5.preimage hcont

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_73606.main) := by
  intro hmain
  have : T2Space E5 := e5_t2
  have : LocallyCompactSpace E5 := e5_locallyCompact
  have : FiniteDimensional ℚ_[5] E5 := Module.Finite.of_basis b5
  rcases hmain with hEq | hVol
  · exact stabilizers_ne (hEq 5 ℚ_[5] E5 finrank_E5 sigma5 sigma5_ne_refl 2 (by decide) L5'
      L5_le_L5' L5'_isMaximalIntegral)
  · have : T2Space (Matrix (Fin 2) (Fin 2) E5) := inferInstanceAs (T2Space (Fin 2 → Fin 2 → E5))
    have : T2Space (UnitaryMat sigma5 2) :=
      ⟨fun {g h} hne => by
        have hne' : uEmb g ≠ uEmb h := fun heq => hne (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          exact unitaryMat_ext h1 h2)
        rcases t2_separation hne' with ⟨U, V, hUo, hVo, hgU, hhV, hUV⟩
        exact ⟨uEmb ⁻¹' U, uEmb ⁻¹' V, hUo.preimage uEmb_isInducing.continuous,
          hVo.preimage uEmb_isInducing.continuous, hgU, hhV, hUV.preimage uEmb⟩⟩
    have hcmul : ContinuousMul (UnitaryMat sigma5 2) := by
      constructor
      rw [uEmb_isInducing.continuous_iff]
      change Continuous (fun p : UnitaryMat sigma5 2 × UnitaryMat sigma5 2 =>
        (p.1.val * p.2.val, p.2.inv * p.1.inv))
      have h1 : Continuous (fun p : UnitaryMat sigma5 2 × UnitaryMat sigma5 2 => p.1.val * p.2.val) :=
        continuous_mat_mul.comp ((continuous_fst.comp (uEmb_isInducing.continuous.comp continuous_fst)).prodMk
          (continuous_fst.comp (uEmb_isInducing.continuous.comp continuous_snd)))
      have h2 : Continuous (fun p : UnitaryMat sigma5 2 × UnitaryMat sigma5 2 => p.2.inv * p.1.inv) :=
        continuous_mat_mul.comp ((continuous_snd.comp (uEmb_isInducing.continuous.comp continuous_snd)).prodMk
          (continuous_snd.comp (uEmb_isInducing.continuous.comp continuous_fst)))
      exact h1.prodMk h2
    have hcinv : ContinuousInv (UnitaryMat sigma5 2) := by
      constructor
      rw [uEmb_isInducing.continuous_iff]
      exact continuous_swap.comp uEmb_isInducing.continuous
    have : IsTopologicalGroup (UnitaryMat sigma5 2) := IsTopologicalGroup.mk
    have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) E5) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → E5))
    have : LocallyCompactSpace (UnitaryMat sigma5 2) :=
      uEmb_isInducing.locallyCompactSpace isClosed_range_uEmb.isLocallyClosed
    let : MeasurableSpace (UnitaryMat sigma5 2) := borel (UnitaryMat sigma5 2)
    have : BorelSpace (UnitaryMat sigma5 2) := ⟨rfl⟩
    let K := stabilizer sigma5 2 (stdLattice 5 E5 2)
    let K' := stabilizer sigma5 2 L5'
    let K₀ : TopologicalSpace.PositiveCompacts (UnitaryMat sigma5 2) :=
      ⟨⟨K, isCompact_K⟩, ⟨1, by rw [isOpen_K.interior_eq]; exact one_mem_K⟩⟩
    let μ := MeasureTheory.Measure.haarMeasure K₀
    have : μ.IsHaarMeasure := MeasureTheory.Measure.isHaarMeasure_haarMeasure K₀
    have hmu_eq : μ K = μ K' :=
      hVol 5 ℚ_[5] E5 finrank_E5 sigma5 sigma5_ne_refl
        ⟨2, e5Coord, e5Homeo.continuous, e5Homeo.symm.continuous⟩
        2 (by decide) L5' L5_le_L5' L5'_isMaximalIntegral stabilizers_ne μ inferInstance
    have hleft : ∀ (g : UnitaryMat sigma5 2) (S : Set (UnitaryMat sigma5 2)),
        μ ((fun h => g * h) '' S) = μ S := by
      intro g S
      have himg : (fun h => g * h) '' S = (fun h => g⁻¹ * h) ⁻¹' S := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨h, hh, rfl⟩
          simpa [inv_mul_cancel_left] using hh
        · intro hx
          exact ⟨g⁻¹ * x, hx, by simp [mul_inv_cancel_left]⟩
      rw [himg]
      exact MeasureTheory.measure_preimage_mul μ g⁻¹ S
    have hK_le : μ K ≤ 2 * μ (K ∩ K') := by
      calc μ K ≤ μ ((K ∩ K') ∪ (fun g => rMat * g) '' (K ∩ K')) :=
            MeasureTheory.measure_mono K_subset_index_two
        _ ≤ μ (K ∩ K') + μ ((fun g => rMat * g) '' (K ∩ K')) :=
            MeasureTheory.measure_union_le _ _
        _ = μ (K ∩ K') + μ (K ∩ K') := by rw [hleft rMat (K ∩ K')]
        _ = 2 * μ (K ∩ K') := (two_mul _).symm
    have hK'_ge : 5 * μ (K ∩ K') ≤ μ K' := by
      let S : Fin 5 → Set (UnitaryMat sigma5 2) := fun k => (fun g => sMat k * g) '' (K ∩ K')
      have hsub : (⋃ k : Fin 5, S k) ⊆ K' := by
        rw [Set.iUnion_subset_iff]
        rintro k x ⟨g, hg, rfl⟩
        exact K'_mul_mem (sMat_mem_K' k) hg.2
      have hmeas : ∀ k : Fin 5, MeasurableSet (S k) := by
        intro k
        have himg : S k = (fun g => (sMat k)⁻¹ * g) ⁻¹' (K ∩ K') := by
          ext x
          simp only [S, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨g, hg, rfl⟩
            simpa [inv_mul_cancel_left] using hg
          · intro hx
            exact ⟨(sMat k)⁻¹ * x, hx, by simp [mul_inv_cancel_left]⟩
        rw [himg]
        exact ((isOpen_K.inter isOpen_K').preimage (continuous_const_mul (sMat k)⁻¹)).measurableSet
      have hdisj : Pairwise (fun k1 k2 => Disjoint (S k1) (S k2)) := fun k1 k2 hne =>
        sMat_coset_disjoint hne
      calc 5 * μ (K ∩ K') = ∑ _k : Fin 5, μ (K ∩ K') := by simp [nsmul_eq_mul]
        _ = ∑ k : Fin 5, μ (S k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (hleft (sMat k) (K ∩ K')).symm
        _ = ∑' k : Fin 5, μ (S k) := (tsum_fintype _).symm
        _ = μ (⋃ k : Fin 5, S k) := (MeasureTheory.measure_iUnion hdisj hmeas).symm
        _ ≤ μ K' := MeasureTheory.measure_mono hsub
    have hKK'_pos : 0 < μ (K ∩ K') :=
      (isOpen_K.inter isOpen_K').measure_pos μ ⟨1, one_mem_K, one_mem_K'⟩
    have hK_lt : μ K < ⊤ := isCompact_K.measure_lt_top
    have hKK'_lt : μ (K ∩ K') < ⊤ := lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hK_lt
    have h5_le_2 : (5 : ENNReal) * μ (K ∩ K') ≤ 2 * μ (K ∩ K') := by
      calc (5 : ENNReal) * μ (K ∩ K') ≤ μ K' := hK'_ge
        _ = μ K := hmu_eq.symm
        _ ≤ 2 * μ (K ∩ K') := hK_le
    have h5_le_2_real : 5 * (μ (K ∩ K')).toReal ≤ 2 * (μ (K ∩ K')).toReal := by
      have hne5 : ((5 : ENNReal) * μ (K ∩ K')) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hKK'_lt.ne
      have hne2 : ((2 : ENNReal) * μ (K ∩ K')) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hKK'_lt.ne
      have hreal := ENNReal.toReal_mono hne2 h5_le_2
      simpa [ENNReal.toReal_mul] using hreal
    have hpos_real : 0 < (μ (K ∩ K')).toReal := ENNReal.toReal_pos hKK'_pos.ne' hKK'_lt.ne
    linarith

end OMA.P_mo_73606

open OMA.S_mo_73606 OMA.P_mo_73606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73606.main) :=
  OMA.P_mo_73606.disproof_aux
