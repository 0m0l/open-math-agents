import OMAStatements.S_mo_290976

open OMA.S_mo_290976
open scoped Matrix
open Filter

private noncomputable def integralFinite (z : ∀ p : Primes, ℤ_[p.val]) : FiniteAdeles :=
  RestrictedProduct.structureMap _ _ _ z

private noncomputable def normalized (z : ∀ p : Primes, ℤ_[p.val]) : SL2 :=
  unipotent (1, integralFinite z)

private theorem normalized_continuous : Continuous normalized := by
  have he : Topology.IsEmbedding
      (RestrictedProduct.structureMap (fun p : Primes => ℚ_[p.val])
        (fun p : Primes => (PadicInt.subring p.val : Set ℚ_[p.val])) cofinite) :=
    RestrictedProduct.isEmbedding_structureMap
  have h : Continuous integralFinite := he.continuous
  have hpair : Continuous (fun z => ((1 : ℝ), integralFinite z)) :=
    continuous_const.prodMk h
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun z => !![(1 : Adeles), (1, integralFinite z); 0, 1])
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact hpair
  · exact continuous_const
  · exact continuous_const

private noncomputable def diagonal (x y : Adeles) (h : x * y = 1) : SL2 :=
  ⟨!![x, 0; 0, y], by simpa [Matrix.det_fin_two]⟩

private theorem orbit_hits (p : Primes) :
    IsConj (unipotent (p.val : Adeles))
      (normalized (fun q => (p.val : ℤ_[q.val]))) := by
  let a : ℝ := Real.sqrt (p.val : ℝ)
  have ha : a * a = (p.val : ℝ) := Real.mul_self_sqrt (by positivity)
  have hne : a ≠ 0 := by
    intro hz
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    simp [hz] at ha
    linarith
  let d : SL2 := diagonal (a⁻¹, 1) (a, 1) (by ext <;> simp [hne])
  refine ⟨⟨d, d⁻¹, mul_inv_cancel d, inv_mul_cancel d⟩, ?_⟩
  change d * unipotent (p.val : Adeles) =
    normalized (fun q => (p.val : ℤ_[q.val])) * d
  apply Subtype.ext
  have hentry : (a⁻¹, (1 : FiniteAdeles)) * (p.val : Adeles) =
      ((1 : ℝ), integralFinite (fun q => (p.val : ℤ_[q.val]))) * (a, 1) := by
    apply Prod.ext
    · change a⁻¹ * (p.val : ℝ) = 1 * a
      rw [← ha, ← mul_assoc, inv_mul_cancel₀ hne]
    · apply DFunLike.ext
      intro q
      simp only [Prod.snd_mul, one_mul, mul_one]
      change (p.val : ℚ_[q.val]) = ((p.val : ℤ_[q.val]) : ℚ_[q.val])
      simp
  change (!![((a⁻¹, 1) : Adeles), 0; 0, (a, 1)]) * !![1, (p.val : Adeles); 0, 1] =
    !![1, ((1 : ℝ), integralFinite (fun q => (p.val : ℤ_[q.val]))); 0, 1] *
      !![((a⁻¹, 1) : Adeles), 0; 0, (a, 1)]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hentry]

private theorem distinct_orbits (p q : Primes) (hpq : p ≠ q) :
    ¬ IsConj (unipotent (p.val : Adeles)) (unipotent (q.val : Adeles)) := by
  rintro ⟨c, hc⟩
  let ev : Adeles →+* ℚ_[p.val] :=
    (RestrictedProduct.evalRingHom _ p).comp (RingHom.snd _ _)
  let cp := Matrix.SpecialLinearGroup.map (n := Fin 2) ev (c : SL2)
  let C : Matrix (Fin 2) (Fin 2) ℚ_[p.val] := cp.val
  let P : ℚ_[p.val] := p.val
  let Q : ℚ_[p.val] := q.val
  have hP : P ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  have h := congrArg (Matrix.SpecialLinearGroup.map (n := Fin 2) ev) hc.eq
  simp only [map_mul] at h
  have hmap (n : ℕ) :
      ((Matrix.SpecialLinearGroup.map ev (unipotent (n : Adeles))).val :
        Matrix (Fin 2) (Fin 2) ℚ_[p.val]) = !![1, (n : ℚ_[p.val]); 0, 1] := by
    change (!![1, (n : Adeles); 0, 1]).map ev = !![1, (n : ℚ_[p.val]); 0, 1]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hmat : C * !![1, P; 0, 1] = !![1, Q; 0, 1] * C := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, hmap, cp, C, P, Q] using congrArg Subtype.val h
  have hz : C 1 0 = 0 := by
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ_[p.val] => m 0 0) hmat
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hh
    exact hh.resolve_left hQ
  have hd : C 0 0 * C 1 1 = 1 := by
    have hh : C.det = 1 := cp.property
    simpa [Matrix.det_fin_two, hz] using hh
  have he : C 0 0 * P = Q * C 1 1 := by
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ_[p.val] => m 0 1) hmat
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hh
    linear_combination hh
  have hs : P * (C 0 0)^2 = Q := by
    linear_combination C 0 0 * he + Q * hd
  have hnon : C 0 0 ≠ 0 := by
    intro hx
    simp [hx] at hd
  have hpv : P.valuation = 1 := Padic.valuation_p
  have hqv : Q.valuation = 0 := by
    change Padic.valuation (q.val : ℚ_[p.val]) = 0
    have hnd : ¬ p.val ∣ q.val := by
      intro hdiv
      exact hpq (Subtype.ext ((Nat.dvd_prime q.property).mp hdiv |>.resolve_left p.property.ne_one))
    rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero]
  have hv := congrArg Padic.valuation hs
  rw [Padic.valuation_mul hP (pow_ne_zero _ hnon), Padic.valuation_pow, hpv, hqv] at hv
  omega

theorem OMA.solution : type_of% @OMA.S_mo_290976.main := by
  refine ⟨fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove,
    Set.range normalized, isCompact_range normalized_continuous, ?_, distinct_orbits⟩
  intro p
  exact ⟨_, ⟨fun q => (p.val : ℤ_[q.val]), rfl⟩, orbit_hits p⟩
