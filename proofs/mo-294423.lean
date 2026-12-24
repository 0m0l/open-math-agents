import OMAStatements.S_mo_294423
import Mathlib

open OMA.S_mo_294423 Polynomial WeierstrassCurve WeierstrassCurve.Affine

private noncomputable instance : CharZero F := by
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  exact charZero_of_injective_algebraMap (IsFractionRing.injective R F)

private theorem smoothT : base.toAffine.Nonsingular 0 0 := by
  norm_num [Affine.nonsingular_iff', Affine.equation_iff, base]

private theorem squareOfIdeal : atT ^ 2 = Ideal.span {xCoord} := by
  rw [pow_two]
  have hn : base.toAffine.negY 0 0 = 0 := by simp [Affine.negY, base]
  have h := CoordinateRing.XYIdeal_neg_mul (W := base.toAffine) smoothT
  simp only [hn, map_zero] at h
  exact h

private theorem degreeOfX : poleDegree xCoord = 2 := by
  have h : xCoord = (X : ℂ[X]) • (1 : R) + (0 : ℂ[X]) • CoordinateRing.mk base.toAffine (X : ℂ[X][X]) := by
    simp [xCoord, CoordinateRing.XClass, CoordinateRing.smul]
  rw [poleDegree, h, CoordinateRing.norm_smul_basis]
  simp

private theorem discriminants : base.Δ ≠ 0 ∧ twist.Δ ≠ 0 := by
  let _ : base.IsShortNF := ⟨rfl,rfl,rfl⟩
  let _ : twist.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hx : intoField xCoord ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (CoordinateRing.XClass_ne_zero 0)
  constructor
  · rw [Δ_of_isShortNF]
    norm_num [base]
  · rw [Δ_of_isShortNF]
    change -(16 : F) * (4 * ((intoField xCoord)^2)^3 + 27 * ((intoField xCoord)^3)^2) ≠ 0
    have he : -(16:F) * (4 * ((intoField xCoord)^2)^3 + 27 * ((intoField xCoord)^3)^2) = -496 * (intoField xCoord)^6 := by ring
    rw [he]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)

private theorem changeParameters : shortChanges := by
  intro c ha hb hc
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have hu : (↑(c.u⁻¹) : F) ≠ 0 := Units.ne_zero _
  have hs : c.s = 0 := by
    simpa [variableChange_a₁, twist, hu, h2] using ha
  have hr : c.r = 0 := by
    simpa [variableChange_a₂, twist, hu, hs, h3] using hb
  have ht : c.t = 0 := by
    simpa [variableChange_a₃, twist, hu, h2] using hc
  exact ⟨hr, hs, ht, by simp [variableChange_a₄, twist, hr, hs, ht],
    by simp [variableChange_a₆, twist, hr, ht]⟩

/-- Patching the condition on all affine local rings by its ideal of denominators. -/
private theorem fromLocal (u : F) (h : ∀ m : Ideal R, m.IsMaximal → atAffinePrime m u) :
    ∃ f ∈ atT, intoField f = u := by
  let J : Ideal R :=
    { carrier := {s | ∃ a ∈ atT, intoField s * u = intoField a}
      zero_mem' := ⟨0, atT.zero_mem, by simp⟩
      add_mem' := by
        rintro r s ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        exact ⟨a+b, atT.add_mem ha hb, by rw [map_add, add_mul, ea, eb, map_add]⟩
      smul_mem' := by
        rintro r s ⟨a, ha, ea⟩
        exact ⟨r*a, atT.mul_mem_left _ ha, by rw [smul_eq_mul, map_mul, mul_assoc, ea, map_mul]⟩ }
  have hj : J = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hJ⟩ := J.exists_le_maximal hn
    obtain ⟨s, a, hs, ha, eq⟩ := h m hm
    exact hs (hJ (show s ∈ J from ⟨a, ha, eq⟩))
  have h1 : (1 : R) ∈ J := by simp [hj]
  obtain ⟨a, ha, e⟩ := h1
  exact ⟨a, ha, by simpa using e.symm⟩

private theorem properPointIdeal : atT ≠ ⊤ := by
  have e : (R ⧸ atT) ≃ₐ[ℂ] ℂ := CoordinateRing.quotientXYIdealEquiv (W' := base.toAffine)
    (x := 0) (y := 0) (by norm_num [Affine.polynomial, base])
  intro ht
  have h1 : (1 : R) ∈ atT := by simp [ht]
  have hz : (1 : R ⧸ atT) = 0 := by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h1)
  simpa using congrArg e hz

/-- A regular function of pole order at most one is constant. The parity
of the two weights prevents cancellation of leading terms at infinity. -/
private theorem smallPole (f : R) (hf : poleDegree f ≤ 1) : ∃ c : ℂ, f = algebraMap ℂ R c := by
  obtain ⟨p,q,hpq⟩ := CoordinateRing.exists_smul_basis_eq f
  have hd : (Algebra.norm ℂ[X] f).degree ≤ (1 : WithBot ℕ) := degree_le_of_natDegree_le hf
  rw [← hpq, CoordinateRing.degree_norm_smul_basis] at hd
  obtain ⟨hp,hq⟩ := max_le_iff.mp hd
  have q0 : q = 0 := by
    by_contra h
    rw [degree_eq_natDegree h] at hq
    rw [two_nsmul] at hq
    have hbad : q.natDegree + q.natDegree + 3 ≤ 1 := by exact_mod_cast hq
    omega
  have p0 : p.natDegree = 0 := by
    by_cases h : p = 0
    · simp [h]
    rw [degree_eq_natDegree h] at hp
    rw [two_nsmul] at hp
    have hsmall : p.natDegree + p.natDegree ≤ 1 := by exact_mod_cast hp
    omega
  refine ⟨p.coeff 0, ?_⟩
  rw [← hpq, q0, zero_smul, add_zero]
  conv_lhs => rw [eq_C_of_natDegree_eq_zero p0]
  simp only [Algebra.smul_def, mul_one]
  exact (IsScalarTower.algebraMap_apply ℂ ℂ[X] R _).symm

private theorem positiveDegreeAtT (f : R) (hT : f ∈ atT) (hf : f ≠ 0) : 1 < poleDegree f := by
  by_contra! hl
  obtain ⟨c,hc⟩ := smallPole f hl
  have hcn : c ≠ 0 := by rintro rfl; simp [hc] at hf
  exact properPointIdeal <| atT.eq_top_of_isUnit_mem hT (hc ▸ (isUnit_iff_ne_zero.mpr hcn).map _)

private theorem degreeMul (f b : R) (hf : f ≠ 0) (hb : b ≠ 0) :
    poleDegree (f*b) = poleDegree f + poleDegree b := by
  have bC := CoordinateRing.basis base.toAffine
  simp only [poleDegree, map_mul, natDegree_mul
    ((Algebra.norm_ne_zero_iff_of_basis bC).mpr hf) ((Algebra.norm_ne_zero_iff_of_basis bC).mpr hb)]

private theorem obstruction (u : Fˣ) :
    ¬ ((∀ m : Ideal R, m.IsMaximal → atAffinePrime m u) ∧ atInfinity u) := by
  rintro ⟨hfin,a,b,hb,eq,hd⟩
  obtain ⟨f,hT,ef⟩ := fromLocal u hfin
  have hf : f ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using ef.symm)
  have hab : f * b = a := (IsFractionRing.injective R F) (by rw [map_mul, ef, eq])
  rw [← hab, degreeMul _ _ hf hb] at hd
  have hgt := positiveDegreeAtT f hT hf
  omega

theorem OMA.solution : type_of% @OMA.S_mo_294423.main :=
  ⟨discriminants.1, discriminants.2, squareOfIdeal, degreeOfX, by omega, changeParameters, obstruction⟩
