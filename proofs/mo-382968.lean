import OMAStatements.S_mo_382968

open CategoryTheory MvPowerSeries

namespace OMA.PseudoNull

private lemma linearCoeff_mul {σ D : Type} [DecidableEq σ] [CommRing D]
    (i : σ) (a b : MvPowerSeries σ D) :
    coeff (Finsupp.single i 1) (a * b) =
      constantCoeff a * coeff (Finsupp.single i 1) b +
        coeff (Finsupp.single i 1) a * constantCoeff b := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp [← coeff_zero_eq_constantCoeff]

private lemma linearCoeff_mul_X {σ D : Type} [DecidableEq σ] [CommRing D]
    (i j : σ) (a : MvPowerSeries σ D) :
    coeff (Finsupp.single i 1) (a * X j) = if i = j then constantCoeff a else 0 := by
  rw [linearCoeff_mul]
  simp [coeff_X, Finsupp.single_left_inj]

-- The kernel of a free presentation is projective when the cokernel has projective dimension
-- at most one, adapted from `projective_of_ext_vanishing` in proofs/AuslanderReiten.auslander_reiten.variants.regular_local.lean.
private lemma projective_ker_of_dimension_le_one {R P M : Type}
    [Ring R] [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup M] [Module R M] (g : P →ₗ[R] M) (hg : Function.Surjective g)
    (h : projectiveDimension (ModuleCat.of R M) ≤ 1) : Module.Projective R g.ker := by
  have h₁ : HasProjectiveDimensionLE (ModuleCat.of R M) 1 :=
    (projectiveDimension_le_iff _ 1).mp h
  have h₂ := ((LinearMap.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₃_iff
    0 inferInstance).mp h₁
  let : Projective (ModuleCat.of R g.ker) := projective_iff_hasProjectiveDimensionLT_one.mpr h₂
  exact ModuleCat.projective_of_module_projective (ModuleCat.of R g.ker)

-- In the quotient by z, every nonzero element of the ideal (x, y) has annihilator (z)
-- over the original ring. The kernel of its presentation has a coefficient functional
-- that cannot lift along the constant coefficient map.
private lemma counterexample (D : Type) [CommRing D] [IsDomain D] :
    ∃ (A : ModuleCat.{0} (MvPowerSeries (Fin 3) D)),
      Module.Finite (MvPowerSeries (Fin 3) D) A ∧
      Module.IsTorsion (MvPowerSeries (Fin 3) D) A ∧
      (¬ ∃ (w : A) (a b : MvPowerSeries (Fin 3) D),
        w ≠ 0 ∧ IsRelPrime a b ∧ a • w = 0 ∧ b • w = 0) ∧
      1 < projectiveDimension A := by
  classical
  let R := MvPowerSeries (Fin 3) D
  let S := MvPowerSeries (Fin 2) D
  let z : R := X 0
  let x : R := X (0 : Fin 2).succ
  let y : R := X (1 : Fin 2).succ
  let π : R →+* S := PowerSeries.constantCoeff.comp (finSuccEquiv D 2).toRingHom
  have hz : π z = 0 := by
    change PowerSeries.constantCoeff (finSuccEquiv D 2 (X 0)) = 0
    rw [finSuccEquiv_X_zero, PowerSeries.constantCoeff_X]
  have hvar (i : Fin 2) : π (X i.succ) = X i := by
    change PowerSeries.constantCoeff (finSuccEquiv D 2 (X i.succ)) = X i
    rw [finSuccEquiv_X_succ, PowerSeries.constantCoeff_C]
  have hx : π x = X 0 := hvar 0
  have hy : π y = X 1 := hvar 1
  have hcc (a : R) : constantCoeff (π a) = constantCoeff a := by
    simpa [π, ← coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff] using
      (coeff_coeff_finSuccEquiv a (k := 0) (x := 0))
  have hπ (a : R) : π a = 0 ↔ z ∣ a := by
    change PowerSeries.constantCoeff (finSuccEquiv D 2 a) = 0 ↔ z ∣ a
    rw [← PowerSeries.X_dvd_iff, ← finSuccEquiv_X_zero (R := D) (n := 2)]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := (finSuccEquiv D 2).surjective b
      exact ⟨c, (finSuccEquiv D 2).injective (by rw [map_mul]; exact hb)⟩
    · exact map_dvd (finSuccEquiv D 2)
  let : Module R S := π.toModule
  let f : R × R →ₗ[R] S :=
    { toFun := fun a ↦ π a.1 * X 0 + π a.2 * X 1
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
        abel
      map_smul' := by
        intro r a
        change π (r * a.1) * X 0 + π (r * a.2) * X 1 =
          π r * (π a.1 * X 0 + π a.2 * X 1)
        simp only [map_mul, mul_add, mul_assoc] }
  let g := f.rangeRestrict
  have hg : Function.Surjective g := f.surjective_rangeRestrict
  refine ⟨ModuleCat.of R f.range, Module.Finite.of_surjective g hg, ?_, ?_, ?_⟩
  · intro w
    have hz' : z ≠ 0 := by
      intro he
      have h := congrArg (coeff (Finsupp.single (0 : Fin 3) 1)) he
      simp [z, coeff_X] at h
    refine ⟨⟨z, mem_nonZeroDivisors_iff_ne_zero.mpr hz'⟩, ?_⟩
    apply Subtype.ext
    change π z * w.1 = 0
    rw [hz, zero_mul]
  · rintro ⟨w, a, b, hw, hab, ha, hb⟩
    have hw' : w.1 ≠ 0 := fun h ↦ hw (Subtype.ext h)
    have image_zero (r : R) (hr : r • w = 0) : π r = 0 := by
      have hm : π r * w.1 = 0 := congrArg Subtype.val hr
      exact (mul_eq_zero.mp hm).resolve_right hw'
    have hu := hab ((hπ _).mp (image_zero a ha)) ((hπ _).mp (image_zero b hb))
    have hzero := hu.map (constantCoeff (σ := Fin 3) (R := D))
    simp [z] at hzero
  · apply lt_of_not_ge
    intro hdim
    let : Module.Projective R g.ker := projective_ker_of_dimension_le_one g hg hdim
    have ker_eq (u : g.ker) : π u.1.1 * X 0 + π u.1.2 * X 1 = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
    have ker_const (u : g.ker) : constantCoeff u.1.1 = 0 := by
      have he := congrArg (coeff (Finsupp.single (0 : Fin 2) 1)) (ker_eq u)
      rw [map_add, linearCoeff_mul_X, linearCoeff_mul_X, map_zero] at he
      simpa [hcc] using he
    let c : R →+* D := constantCoeff
    let : Module R D := c.toModule
    let q : R →ₗ[R] D :=
      { toFun := c
        map_add' := map_add c
        map_smul' := map_mul c }
    let ell : g.ker →ₗ[R] D :=
      { toFun := fun u ↦ coeff (Finsupp.single (0 : Fin 3) 1) u.1.1
        map_add' := by
          intro u v
          exact map_add _ u.1.1 v.1.1
        map_smul' := by
          intro a u
          change coeff (Finsupp.single (0 : Fin 3) 1) (a * u.1.1) =
            constantCoeff a * coeff (Finsupp.single (0 : Fin 3) 1) u.1.1
          rw [linearCoeff_mul, ker_const, mul_zero, add_zero] }
    obtain ⟨l, hl⟩ := Module.projective_lifting_property q ell
      (fun d ↦ ⟨C d, by
        change constantCoeff (C d : R) = d
        exact constantCoeff_C d⟩)
    have in_ker (a b : R) (h : π a * X 0 + π b * X 1 = 0) : (a, b) ∈ g.ker := by
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext h
    let k : g.ker := ⟨(z, 0), in_ker z 0 (by simp [hz])⟩
    let k' : g.ker := ⟨(0, z), in_ker 0 z (by simp [hz])⟩
    let j : g.ker := ⟨(y, -x), in_ker y (-x) (by
      rw [map_neg, hx, hy, neg_mul, mul_comm (X (1 : Fin 2)) (X 0), add_neg_cancel])⟩
    have hrel : y • k - x • k' = z • j := by
      apply Subtype.ext
      change (y * z - x * 0, y * 0 - x * z) = (z * y, z * -x)
      rw [mul_zero, sub_zero, mul_zero, zero_sub, mul_neg, mul_comm y z, mul_comm x z]
    have hvanish : constantCoeff (l k) = 0 := by
      have he : y * l k - x * l k' = z * l j := by
        simpa only [map_sub, map_smul, smul_eq_mul] using congrArg l hrel
      rw [mul_comm y, mul_comm x, mul_comm z] at he
      have he' := congrArg (coeff (Finsupp.single (1 : Fin 2).succ 1)) he
      change coeff (Finsupp.single (1 : Fin 2).succ 1) (l k * X (1 : Fin 2).succ -
        l k' * X (0 : Fin 2).succ) = coeff (Finsupp.single (1 : Fin 2).succ 1) (l j * X 0) at he'
      rw [map_sub, linearCoeff_mul_X, linearCoeff_mul_X, linearCoeff_mul_X] at he'
      simpa using he'
    have he := LinearMap.congr_fun hl k
    change constantCoeff (l k) = coeff (Finsupp.single (0 : Fin 3) 1) z at he
    simp [hvanish, z, coeff_X] at he

end OMA.PseudoNull

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382968.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨A, hfinite, htorsion, hnull, hdim⟩ := OMA.PseudoNull.counterexample (PadicInt 2)
  exact hnull ((h 2 3 (by decide) A hfinite htorsion).mpr hdim)
