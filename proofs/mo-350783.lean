import OMAStatements.S_mo_350783

open OMA.S_mo_350783
open scoped Padic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem pointCoordMap {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) {t : A} {s : B} (h : g t = s) (x : DilatationPoint t) :
    (h ▸ DilatationPoint.map g x : DilatationPoint s).coord = g x.coord := by
  subst s
  rfl

private theorem rangeNorm (v : ℚ_[2]ˣ) :
    v ∈ latticeImageMap.range ↔ ‖(v : ℚ_[2])‖ = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact PadicInt.norm_units (scalarAut.symm x)
  · intro h
    refine ⟨scalarAut (PadicInt.mkUnits h), ?_⟩
    apply Units.ext
    change (((scalarAut.symm (scalarAut (PadicInt.mkUnits h)) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = (v : ℚ_[2])
    rw [MulEquiv.symm_apply_apply]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_350783.main := by
  classical
  haveI : Algebra.Smooth ℤ_[2] (Polynomial ℤ_[2]) :=
    by constructor <;> infer_instance
  haveI : Algebra.Smooth (Polynomial ℤ_[2]) (ModelRing (2 : ℤ_[2])) :=
    Algebra.Smooth.of_isLocalization_Away (denominator (2 : ℤ_[2]))
  haveI : Algebra.Smooth ℤ_[2] (ModelRing (2 : ℤ_[2])) :=
    Algebra.Smooth.comp ℤ_[2] (Polynomial ℤ_[2]) _
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _
    constructor
    · intro f g h
      apply IsLocalization.algHom_ext (Submonoid.powers (denominator (2 : ℤ_[2])))
      apply Polynomial.algHom_ext
      exact congrArg DilatationPoint.coord h
    · intro x
      let f : Polynomial ℤ_[2] →ₐ[ℤ_[2]] A := Polynomial.aeval x.coord
      have h : IsUnit (f (denominator (2 : ℤ_[2]))) := by
        simpa [f, denominator, ← x.unit_eq] using x.unit.isUnit
      refine ⟨IsLocalization.Away.liftAlgHom _ h, ?_⟩
      apply DilatationPoint.coordEmbedding.injective
      change IsLocalization.Away.liftAlgHom _ h (coordinate _) = x.coord
      simp [coordinate, f]
  · intro A B _ _ _ _ f g
    apply DilatationPoint.coordEmbedding.injective
    exact (pointCoordMap g.toRingHom (g.commutes 2) (toPoint f)).symm
  · intro A _ _
    let t : A := algebraMap ℚ_[2] A ((algebraMap ℤ_[2] ℚ_[2]) 2)
    have ht : IsUnit t := by
      apply IsUnit.map
      apply isUnit_iff_ne_zero.mpr
      norm_num
    obtain ⟨u, hu⟩ := ht
    change Function.Bijective (DilatationPoint.toUnits t)
    constructor
    · intro x y h
      apply DilatationPoint.coordEmbedding.injective
      have hh : (x.unit : A) = (y.unit : A) := congrArg Units.val h
      rw [x.unit_eq, y.unit_eq] at hh
      have hh2 : t * x.coord = t * y.coord := add_left_cancel hh
      exact (u.isUnit.mul_right_inj.mp (congrArg (fun a : A => a) (show (u : A) * x.coord = (u : A) * y.coord from by simpa only [hu] using hh2)))
    · intro v
      refine ⟨⟨(↑u⁻¹ : A) * ((v : A) - 1), v, ?_⟩, rfl⟩
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      ring
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨scalarAut x.unit, by change fieldUnits (scalarAut.symm (scalarAut x.unit)) = fieldUnits x.unit; rw [MulEquiv.symm_apply_apply]⟩
    · rintro ⟨x, rfl⟩
      let u := scalarAut.symm x
      have h : PadicInt.toZMod (p := 2) (u : ℤ_[2]) = 1 := by
        have hn := (u.isUnit.map (PadicInt.toZMod (p := 2))).ne_zero
        generalize PadicInt.toZMod (p := 2) (u : ℤ_[2]) = z at *
        fin_cases z
        · exact (hn rfl).elim
        · rfl
      have hm : (u : ℤ_[2]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, h, sub_self]
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      refine ⟨⟨a, u, ?_⟩, rfl⟩
      linear_combination ha
  · have he := Units.isEmbedding_val₀ (G₀ := ℚ_[2])
    apply he.isCompact_iff.mpr
    have hs : Units.val '' (latticeImageMap.range : Set (ℚ_[2]ˣ)) = Metric.sphere (0 : ℚ_[2]) 1 := by
      ext x
      rw [Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (rangeNorm v).mp hv
      · intro hx
        have hn : x ≠ 0 := by intro h; simp [h] at hx
        exact ⟨Units.mk0 x hn, (rangeNorm _).mpr hx, rfl⟩
    rw [hs]
    exact isCompact_sphere _ _
  · intro H hH v hv
    obtain ⟨C, hC⟩ := hH.bddAbove_image (f := fun v : ℚ_[2]ˣ => ‖(v : ℚ_[2])‖)
      (continuous_norm.comp Units.continuous_val).continuousOn
    have hb (w : ℚ_[2]ˣ) (hw : w ∈ H) : ‖(w : ℚ_[2])‖ ≤ 1 := by
      by_contra! h
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
      have hh := hC ⟨w ^ n, H.pow_mem hw n, rfl⟩
      simp only [Units.val_pow_eq_pow_val, norm_pow] at hh
      exact (not_lt_of_ge hh) hn
    apply (rangeNorm v).mpr
    have h1 := hb v hv
    have h2 := hb v⁻¹ (H.inv_mem hv)
    rw [Units.val_inv_eq_inv_val, norm_inv] at h2
    have hp : 0 < ‖(v : ℚ_[2])‖ := norm_pos_iff.mpr v.ne_zero
    exact le_antisymm h1 ((inv_le_one₀ hp).mp h2)
  · intro S _ _ _ _ h
    obtain ⟨I, hI⟩ := Ideal.exists_maximal S
    letI := hI
    have hi := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[2]) I
    have hm : algebraMap ℤ_[2] S 2 ∈ I := by
      change (2 : ℤ_[2]) ∈ I.comap (algebraMap ℤ_[2] S)
      rw [IsLocalRing.eq_maximalIdeal hi, IsLocalRing.mem_maximalIdeal]
      exact PadicInt.p_nonunit
    let A := S ⧸ I
    let t : A := algebraMap S A (algebraMap ℤ_[2] S 2)
    have hz : t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    have htwo : (2 : A) = 0 := by simpa only [t, map_ofNat] using hz
    obtain ⟨e⟩ := h A
    let x : DilatationPoint t := ⟨1, 1, by simp [hz]⟩
    have hx : x * x = 1 := by
      apply DilatationPoint.coordEmbedding.injective
      change (1 : A) + 1 + t * 1 * 1 = 0
      simpa [hz, ← two_mul] using htwo
    let v := scalarAut.symm (e x)
    have hv : v * v = 1 := by
      change (scalarAut.symm.toMonoidHom.comp e.toMonoidHom) x *
        (scalarAut.symm.toMonoidHom.comp e.toMonoidHom) x = 1
      rw [← map_mul, hx, map_one]
    have hv' : (v : A) * (v : A) = 1 := congrArg Units.val hv
    have hs : ((v : A) - 1)^2 = 0 := by
      calc
        _ = (v : A) * (v : A) - 2 * (v : A) + 1 := by ring
        _ = 0 := by rw [hv', htwo]; norm_num [show (1 : A) + 1 = 0 by simpa [← two_mul] using htwo]
    have hv1 : v = 1 := Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))
    have he1 : e x = 1 := scalarAut.symm.injective (by simpa [v] using hv1)
    have hxx : x = 1 := e.injective (by simpa using he1)
    exact one_ne_zero (congrArg DilatationPoint.coord hxx)
