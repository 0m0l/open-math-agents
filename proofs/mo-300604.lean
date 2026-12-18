import OMAStatements.S_mo_300604

namespace OMA

lemma conjugateSqrtTwo : ∃ T : ℝ →+ ℝ,
    T 1 = 1 ∧ ∀ x : ℝ, T (Real.sqrt 2 * x) = -Real.sqrt 2 * T x := by
  let p := Submodule.span ℚ ({1} : Set ℝ)
  have hr : Real.sqrt 2 ∉ p := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨L, hL, hLr⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hr 1
  have hL1 : L 1 = 0 := by
    let u : p := ⟨1, Submodule.subset_span (by simp)⟩
    exact LinearMap.congr_fun hL u
  let T : ℝ →+ ℝ :=
    { toFun := fun x => (L (Real.sqrt 2 * x) : ℝ) - Real.sqrt 2 * (L x : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp only [mul_add, map_add, Rat.cast_add]; ring }
  refine ⟨T, ?_, ?_⟩
  · change (L (Real.sqrt 2 * 1) : ℝ) - Real.sqrt 2 * (L 1 : ℝ) = 1
    simp [hL1, hLr]
  · intro x
    change (L (Real.sqrt 2 * (Real.sqrt 2 * x)) : ℝ) - Real.sqrt 2 * (L (Real.sqrt 2 * x) : ℝ) = _
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← mul_assoc, hsq, two_mul, map_add, Rat.cast_add]
    change _ = -Real.sqrt 2 * ((L (Real.sqrt 2 * x) : ℝ) - Real.sqrt 2 * (L x : ℝ))
    linear_combination -(L x : ℝ) * hsq

lemma conjugateBlend (T : ℝ →+ ℝ)
    (hT : ∀ x : ℝ, T (Real.sqrt 2 * x) = -Real.sqrt 2 * T x) (a b : ℝ) :
    T ((-1 - Real.sqrt 2) * a + b) =
      (2 - Real.sqrt 2) * T b + (Real.sqrt 2 - 1) * T (a + b) := by
  rw [show (-1 - Real.sqrt 2) * a + b = -a + -(Real.sqrt 2 * a) + b by ring]
  simp only [map_add, map_neg, hT]
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_300604.main := by
  classical
  intro d hd h
  obtain ⟨T, hT1, hT⟩ := OMA.conjugateSqrtTwo
  let E := EuclideanSpace ℝ (Fin d)
  let i : Fin d := ⟨0, hd⟩
  let P : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  let v : E := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))
  have hPv : P v = 1 := rfl
  let t : ℝ := -1 - Real.sqrt 2
  let S : Finset E := {0, v}
  let c : E → Fin 2 := fun z => if 0 ≤ T (P z) then 0 else 1
  have hc0 (z : E) : c z = 0 ↔ 0 ≤ T (P z) := by
    by_cases hz : 0 ≤ T (P z) <;> simp [c, hz]
  have hc1 (z : E) : c z = 1 ↔ T (P z) < 0 := by
    by_cases hz : 0 ≤ T (P z) <;> simp [c, hz, not_lt.mpr, not_le.mp]
  have hnon : ∃ x y, c x ≠ c y := by
    refine ⟨0, -v, ?_⟩
    rw [(hc0 0).2 (by simp), (hc1 (-v)).2 (by simp [hPv, hT1])]
    decide
  have ht : t < 0 := by dsimp [t]; linarith [Real.sqrt_nonneg 2]
  have hout : t • v ∉ convexHull ℝ (S : Set E) := by
    rw [show (S : Set E) = ({0, v} : Set E) by simp [S], convexHull_pair]
    rintro ⟨a, b, ha, hb, _, he⟩
    have hp := congrArg (fun z : E => P z) he
    simp only [map_smul, smul_zero, zero_add, hPv, smul_eq_mul, mul_one] at hp
    linarith
  have hs : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have same (f : E →ᵃ[ℝ] E) (hcol : c (f v) = c (f 0)) : c (f (t • v)) = c (f 0) := by
    have hf (w : E) : f w = f.linear w + f 0 := by
      simpa only [vadd_eq_add, add_zero] using f.map_vadd (0 : E) w
    have hl : f.linear v = f v - f 0 := eq_sub_of_add_eq (hf v).symm
    have hbar : f (t • v) = t • (f v - f 0) + f 0 := by
      rw [hf (t • v), map_smul, hl]
    have hblend : T (P (f (t • v))) =
        (2 - Real.sqrt 2) * T (P (f 0)) + (Real.sqrt 2 - 1) * T (P (f v)) := by
      rw [hbar, map_add, map_smul, map_sub, smul_eq_mul]
      simpa only [sub_add_cancel] using
        OMA.conjugateBlend T hT (P (f v) - P (f 0)) (P (f 0))
    by_cases hsign : 0 ≤ T (P (f 0))
    · have hz := (hc0 _).2 hsign
      have hsign' := (hc0 _).1 (hcol.trans hz)
      rw [hz]
      apply (hc0 _).2
      rw [hblend]
      exact add_nonneg (mul_nonneg (by linarith [hs.2]) hsign)
        (mul_nonneg (by linarith [hs.1]) hsign')
    · have hneg := lt_of_not_ge hsign
      have hz := (hc1 _).2 hneg
      have hneg' := (hc1 _).1 (hcol.trans hz)
      rw [hz]
      apply (hc1 _).2
      rw [hblend]
      exact add_neg (mul_neg_of_pos_of_neg (by linarith [hs.2]) hneg)
        (mul_neg_of_pos_of_neg (by linarith [hs.1]) hneg')
  obtain ⟨f, hf, hsame, hdiff⟩ := h 2 c hnon S (t • v) hout
  have hcol := hsame v (by simp [S]) 0 (by simp [S])
  apply hdiff 0 (by simp [S])
  rcases hf with ⟨a, _, b, hab⟩ | hi
  · let g : E →ᵃ[ℝ] E := a • AffineMap.id ℝ E + AffineMap.const ℝ E b
    have hg (x : E) : g x = f x := (hab x).symm
    rw [← hg (t • v), ← hg 0]
    exact same g (by simpa only [hg] using hcol)
  · exact same hi.affineIsometryOfStrictConvexSpace.toAffineMap hcol
