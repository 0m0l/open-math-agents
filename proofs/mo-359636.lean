import OMAStatements.S_mo_359636

namespace OMA.P_mo_359636

open AlgebraicGeometry CategoryTheory OMA.S_mo_359636

noncomputable section

private abbrev LineRing := MvPolynomial (Fin 2) ℂ
private abbrev lineGrade := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

local instance : GradedAlgebra lineGrade := MvPolynomial.gradedAlgebra

private def pole : Series := HahnSeries.single (-1) 1

private def expansion : Polynomial ℂ →ₐ[ℂ] Series := Polynomial.aeval pole

private def lineDehom : LineRing →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, 1]

private def lineAffine : Subalgebra ℂ Series := expansion.range

private theorem expansion_monomial (n : ℕ) (c : ℂ) :
    expansion (Polynomial.monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  rw [expansion, Polynomial.aeval_monomial]
  have hC : algebraMap ℂ Series c = (HahnSeries.C c : Series) := by
    rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rfl
  rw [hC, HahnSeries.C_apply, pole, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

private theorem expansion_coeff (p : Polynomial ℂ) (i : ℤ) :
    (expansion p).coeff i = if i ≤ 0 then p.coeff (-i).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split <;> simp_all
  | monomial n c =>
    rw [expansion_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hi : i ≤ 0
    · rw [if_pos hi]
      have h : (i = -(n : ℤ)) ↔ (n = (-i).toNat) := by omega
      simp only [h]
    · rw [if_neg hi, if_neg]
      omega

private theorem expansion_injective : Function.Injective expansion := by
  intro p q h
  ext n
  simpa [expansion_coeff] using
    congrArg (fun f : Series => f.coeff (-(n : ℤ))) h

private theorem expansion_poleBound (n : ℕ) (p : Polynomial ℂ) :
    PoleBound n (expansion p) ↔ p.natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h k hk
    simpa [expansion_coeff] using h (-(k : ℤ)) (by omega)
  · intro h i hi
    rw [expansion_coeff, if_pos (by omega)]
    exact h _ (by omega)

set_option maxHeartbeats 800000 in
private theorem lineDehom_degree {n : ℕ} {q : LineRing} (hq : q ∈ lineGrade n) :
    (lineDehom q).natDegree ≤ n := by
  rw [lineDehom, q.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  change (Polynomial.C (q.coeff m) * (Polynomial.X ^ m 0 * 1 ^ m 1)).natDegree ≤ n
  simp only [one_pow, mul_one]
  apply (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
  have hn := (show q.IsHomogeneous n from hq) (MvPolynomial.mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hn
  omega

private theorem line_graded_inj (n : ℕ) :
    Set.InjOn (expansion.comp lineDehom) (lineGrade n : Set LineRing) := by
  intro p hp q hq h
  have hdehom : lineDehom p = lineDehom q := expansion_injective h
  have hp' : (lineDehom p).homogenize n = p :=
    Polynomial.homogenize_eq_of_isHomogeneous hp rfl
  have hq' : (lineDehom q).homogenize n = q :=
    Polynomial.homogenize_eq_of_isHomogeneous hq rfl
  rw [← hp', ← hq', hdehom]

private theorem line_graded_range (n : ℕ) :
    (expansion.comp lineDehom) '' (lineGrade n : Set LineRing) =
      {f | f ∈ lineAffine ∧ PoleBound n f} := by
  ext f
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨lineDehom q, rfl⟩, (expansion_poleBound _ _).mpr (lineDehom_degree hq)⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    refine ⟨p.homogenize n, Polynomial.isHomogeneous_homogenize p, ?_⟩
    change expansion (lineDehom (p.homogenize n)) = expansion p
    rw [lineDehom, Polynomial.aeval_homogenize_X_one _ ((expansion_poleBound _ _).mp hp)]

private theorem line_constants (f : Series) (hf : f ∈ lineAffine) (hbound : PoleBound 0 f) :
    ∃ c : ℂ, f = algebraMap ℂ Series c := by
  obtain ⟨p, rfl⟩ := hf
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero ((expansion_poleBound _ _).mp hbound)]
  exact Polynomial.aeval_C _ _

private theorem line_pole_orders :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f ∈ lineAffine, PoleBound n f ∧ f.coeff (-(n : ℤ)) ≠ 0 := by
  refine ⟨0, fun n _ => ⟨expansion (Polynomial.X ^ n), ⟨_, rfl⟩, ?_, ?_⟩⟩
  · exact (expansion_poleBound _ _).mpr (by simp)
  · rw [expansion_coeff, if_pos (by omega)]
    simp

private theorem line_proper : IsProper (curveMap lineGrade) := by
  let : IsScalarTower ℂ (lineGrade 0) LineRing :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := lineGrade 0) (A := LineRing) (fun _ => rfl)
  let : Algebra.FiniteType (lineGrade 0) LineRing :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (lineGrade 0) LineRing
  let : IsIso (CommRingCat.ofHom (algebraMap ℂ (lineGrade 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨by
      intro c d h
      have hc : (MvPolynomial.C c : LineRing) = MvPolynomial.C d :=
        congrArg (fun x : lineGrade 0 => (x : LineRing)) h
      exact MvPolynomial.C_injective (Fin 2) ℂ hc, by
      intro x
      have hx : (x : LineRing) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0 := x.property
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, Subtype.ext hc⟩⟩
  unfold curveMap
  infer_instance

private abbrev lineStabilizer := stabilizer lineAffine ⊤ 1

private theorem mem_lineStabilizer (w : Series) : w ∈ lineStabilizer ↔ w ∈ lineAffine := by
  have hpoint (f : Series) : f ∈ kricheverPoint lineAffine ⊤ 1 ↔ f ∈ lineAffine := by
    constructor
    · rintro ⟨a, _, rfl⟩
      simp only [one_mul]
      exact a.property
    · intro hf
      exact ⟨⟨f, hf⟩, trivial, (one_mul _).symm⟩
  constructor
  · intro hw
    have h := hw 1 ((hpoint 1).mpr lineAffine.one_mem)
    simpa using (hpoint (w * 1)).mp h
  · intro hw
    exact fun f hf => (hpoint (w * f)).mpr (lineAffine.mul_mem hw ((hpoint f).mp hf))

private theorem lineStabilizer_not_field : ¬IsField lineStabilizer := by
  intro hfield
  have hpole : pole ∈ lineStabilizer :=
    (mem_lineStabilizer _).mpr ⟨Polynomial.X, Polynomial.aeval_X _⟩
  let a : lineStabilizer := ⟨pole, hpole⟩
  have ha : a ≠ 0 := by
    intro h
    have hzero := congrArg (fun f : lineStabilizer => (f : Series).coeff (-1)) h
    change pole.coeff (-1) = (0 : Series).coeff (-1) at hzero
    simp [pole] at hzero
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha
  have hb' : pole * (b : Series) = 1 := congrArg Subtype.val hb
  obtain ⟨p, hp⟩ := (mem_lineStabilizer _).mp b.property
  rw [← hp, pole] at hb'
  have hc := congrArg (fun f : Series => f.coeff 0) hb'
  change (HahnSeries.single (-1) (1 : ℂ) * expansion p).coeff 0 = (1 : Series).coeff 0 at hc
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_one, if_pos rfl] at hc
  norm_num [expansion_coeff] at hc

theorem no_recovery : ¬ (type_of% @OMA.S_mo_359636.main) := by
  intro h
  have hTop : (⊤ : Ideal lineAffine) ≠ ⊥ := top_ne_bot
  obtain ⟨e, he⟩ := h lineGrade lineAffine (expansion.comp lineDehom)
    line_graded_inj line_graded_range line_constants line_pole_orders ⊤ hTop 1 one_ne_zero
  let : IsProper (curveMap lineGrade) := line_proper
  have : IsProper (spectralMap lineAffine ⊤ 1) := he ▸
    (show IsProper (e.hom ≫ curveMap lineGrade) from inferInstance)
  exact lineStabilizer_not_field
    ((Scheme.ΓSpecIso (.of lineStabilizer)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isField
      (isField_of_universallyClosed ℂ (spectralMap lineAffine ⊤ 1)))

end

end OMA.P_mo_359636

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359636.main) :=
  OMA.P_mo_359636.no_recovery
