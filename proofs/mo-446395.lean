import OMAStatements.S_mo_446395

/-!
# Unbounded intrinsic diameter with a bounded plane section

Disproof of the uniform estimate in question 1 of MathOverflow 446395.
We construct smooth surfaces in complex projective 3-space with a section of
inner diameter at most 3π. A finite collection of tangent disks forces paths
from a chosen affine point to the section to have arbitrarily large length.
The argument uses finite partitions and applies to all continuous cone paths.

Geometric background: Globevnik, Annals of Mathematics 182 (2015), 1067–1091,
and Alarcón–Forstnerič, Mediterranean Journal of Mathematics 21 (2024), Lemma 2.1.
The finite construction is proved here using Mathlib.
-/

/-! ## Metric estimates and the projective equation -/

open scoped ENNReal NNReal

namespace OMA.S_mo_446395

variable {ι : Type*} [Fintype ι]

theorem refute_of_witnesses (A : ℝ≥0)
    (h : ∀ B : ℝ≥0, ∃ (F : MvPolynomial (Fin 4) ℂ) (v x y : Fin 4 → ℂ),
      IsSmoothHypersurface F ∧ v ≠ 0 ∧ innerDiam (hyperplaneSection F v) ≤ (A : ℝ≥0∞) ∧
      x ∈ hypersurfaceCone F ∧ y ∈ hypersurfaceCone F ∧
      (B : ℝ≥0∞) < innerDist (hypersurfaceCone F) x y) :
    ¬ Claim := by
  intro hC
  obtain ⟨B, hB⟩ := hC 3 (by norm_num) A
  obtain ⟨F, v, x, y, hF, hv, hd, hx, hy, hlt⟩ := h B
  have h1 : minSectionDiam F ≤ (A : ℝ≥0∞) := by
    unfold minSectionDiam
    exact iInf_le_of_le v (iInf_le_of_le hv hd)
  have h2 : innerDiam (hypersurfaceCone F) ≤ (B : ℝ≥0∞) := hB F hF h1
  have h3 : innerDist (hypersurfaceCone F) x y ≤ innerDiam (hypersurfaceCone F) := by
    unfold innerDiam
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  exact lt_irrefl _ (lt_of_lt_of_le hlt (h3.trans h2))

private theorem norm_sq_cast (a : ℂ) : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- Complex Lagrange identity, with the factor two from ordered pairs. -/
theorem sum_minors (z w : ι → ℂ) :
    (∑ i, ∑ j, ‖z i * w j - w i * z j‖ ^ 2) =
      2 * ((hermNorm z * hermNorm w) ^ 2 - ‖herm z w‖ ^ 2) := by
  classical
  have hn (u : ι → ℂ) : hermNorm u ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_pow, hn, hn]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    norm_sq_cast, herm, star_sum, star_mul, star_star]
  calc
    _ = ∑ i, ∑ j,
        (star (z i) * z i * (star (w j) * w j) +
         star (w i) * w i * (star (z j) * z j) -
         star (w i) * z i * (star (z j) * w j) -
         star (z i) * w i * (star (w j) * z j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [star_sub, star_mul]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring

/-- Keeping just the minors involving the affine chart coordinate. -/
theorem chart_minors (z w : ι → ℂ) (k : ι) :
    ∑ i, ‖z k * w i - w k * z i‖ ^ 2 ≤
      (hermNorm z * hermNorm w) ^ 2 - ‖herm z w‖ ^ 2 := by
  classical
  let M := fun i j => ‖z i * w j - w i * z j‖ ^ 2
  have symm (i : ι) : M i k = M k i := by
    dsimp [M]
    rw [mul_comm (z i), mul_comm (w i), norm_sub_rev]
  have h : ∑ i ∈ Finset.univ.erase k, M k i ≤
      ∑ i ∈ Finset.univ.erase k, ∑ j, M i j := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← symm]
    exact Finset.single_le_sum (f := M i) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have diagonal : M k k = 0 := by simp [M, mul_comm]
  have split := Finset.add_sum_erase Finset.univ (fun i => ∑ j, M i j) (Finset.mem_univ k)
  have row := Finset.add_sum_erase Finset.univ (M k) (Finset.mem_univ k)
  rw [diagonal, zero_add] at row
  rw [row] at h
  have identity : (∑ i, ∑ j, M i j) =
      2 * ((hermNorm z * hermNorm w) ^ 2 - ‖herm z w‖ ^ 2) := sum_minors z w
  change (∑ i, M k i) ≤ _
  linarith

/-- Euclidean distance after division by the chart coordinate k. -/
noncomputable def chartStep (k : ι) (z w : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖w i / w k - z i / z k‖ ^ 2)

private theorem hermNorm_pos_of_coord {z : ι → ℂ} {k : ι} (hz : z k ≠ 0) :
    0 < hermNorm z := by
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- The product hypothesis holds for any two lifts of points in the closed unit chart ball. -/
theorem chartStep_le (k : ι) (z w : ι → ℂ) (hz : z k ≠ 0) (hw : w k ≠ 0)
    (hball : hermNorm z * hermNorm w ≤ 2 * (‖z k‖ * ‖w k‖)) :
    chartStep k z w ≤ 2 * fsDist z w := by
  let a := hermNorm z * hermNorm w
  let b := ‖z k‖ * ‖w k‖
  have ha : 0 < a := mul_pos (hermNorm_pos_of_coord hz) (hermNorm_pos_of_coord hw)
  have hb : 0 < b := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  let D := ∑ i, ‖z k * w i - w k * z i‖ ^ 2
  have hd : D ≤ a ^ 2 - ‖herm z w‖ ^ 2 := chart_minors z w k
  have hj : chartStep k z w = Real.sqrt D / b := by
    have he (i : ι) : w i / w k - z i / z k = (z k * w i - w k * z i) / (z k * w k) := by
      field_simp
    unfold chartStep
    simp_rw [he, norm_div, norm_mul, div_pow]
    rw [← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq hb.le]
  have hfs : 0 ≤ fsDist z w := Real.arccos_nonneg _
  have hs : Real.sqrt D ≤ a * fsDist z w := by
    calc
      _ ≤ Real.sqrt (a ^ 2 - ‖herm z w‖ ^ 2) := Real.sqrt_le_sqrt hd
      _ = a * Real.sin (fsDist z w) := by
        have hsq : a ^ 2 - ‖herm z w‖ ^ 2 = a ^ 2 * (1 - (‖herm z w‖ / a) ^ 2) := by
          field_simp
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, fsDist, Real.sin_arccos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sin_le hfs) ha.le
  rw [hj, div_le_iff₀ hb]
  exact hs.trans ((mul_le_mul_of_nonneg_right hball hfs).trans_eq (by dsimp [b]; ring))

/-- Every path has a finite sequence of samples in the chart ball with large chord sum. -/
def HasChartPartitions (S : Set (ι → ℂ)) (x y : ι → ℂ) (k : ι) (L : ℝ) : Prop :=
    ∀ γ : Path x y, (∀ t, γ t ∈ S) →
      ∃ (m : ℕ) (u : ℕ → unitInterval), Monotone u ∧
        (∀ i ≤ m, γ (u i) k ≠ 0 ∧ hermNorm (γ (u i)) ≤ Real.sqrt 2 * ‖γ (u i) k‖) ∧
        2 * L ≤ ∑ i ∈ Finset.range m, chartStep k (γ (u (i + 1))) (γ (u i))

/-- Only one finite partition of a prefix of each path is needed for the lower bound. -/
theorem innerDist_ge_of_chart_partitions (S : Set (ι → ℂ)) (x y : ι → ℂ) (k : ι) (L : ℝ)
    (h : HasChartPartitions S x y k L) :
    ENNReal.ofReal L ≤ innerDist S x y := by
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  obtain ⟨m, u, hu, hb, hsum⟩ := h γ hγ
  refine le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu ?_))
  have hp (i : ℕ) (_ : i ∈ Finset.range m) :
      0 ≤ fsDist (γ (u (i + 1))) (γ (u i)) := Real.arccos_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg hp]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [Finset.mul_sum]
  refine hsum.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  obtain ⟨hz, hz'⟩ := hb (i + 1) hi'
  obtain ⟨hw, hw'⟩ := hb i hi'.le
  apply chartStep_le k _ _ hz hw
  refine (mul_le_mul hz' hw' (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

section Surfaces

open MvPolynomial

/-- Coordinates are W, X, Y, Z in that order. The lower degree part is absorbed into W² R. -/
noncomputable def surface (d : ℕ) (R : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ 2 * R + (X 1 ^ d + X 2 ^ d + X 0 * X 3 ^ (d - 1))

theorem surface_homogeneous {d : ℕ} (hd : 3 ≤ d) {R : MvPolynomial (Fin 4) ℂ}
    (hR : R.IsHomogeneous (d - 2)) : (surface d R).IsHomogeneous d := by
  have hp (i : Fin 4) (m : ℕ) : (X i ^ m : MvPolynomial (Fin 4) ℂ).IsHomogeneous m := by
    simpa using (isHomogeneous_X ℂ i).pow m
  have hw := (hp 0 2).mul hR
  have hz := (isHomogeneous_X ℂ (0 : Fin 4)).mul (hp 3 (d - 1))
  rw [show 2 + (d - 2) = d by omega] at hw
  rw [show 1 + (d - 1) = d by omega] at hz
  exact hw.add (((hp 1 d).add (hp 2 d)).add hz)

/-- Along W = 0 the lower degree terms do not affect any first derivative. -/
theorem surface_regular_at_infinity {d : ℕ} (hd : 3 ≤ d) (R : MvPolynomial (Fin 4) ℂ)
    (u : Fin 4 → ℂ) (hu : u ≠ 0) (hw : u 0 = 0) :
    ∃ i, eval u (pderiv i (surface d R)) ≠ 0 := by
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hx : u 1 = 0
  · by_cases hy : u 2 = 0
    · have hz : u 3 ≠ 0 := by
        intro hz
        apply hu
        funext i
        fin_cases i <;> assumption
      refine ⟨0, ?_⟩
      simp [surface, hw, hz]
    · refine ⟨2, ?_⟩
      simp [surface, hw, hn, hy]
  · refine ⟨1, ?_⟩
    simp [surface, hw, hn, hx]

theorem surface_smooth_of_affine {d : ℕ} (hd : 3 ≤ d) {R : MvPolynomial (Fin 4) ℂ}
    (hR : R.IsHomogeneous (d - 2))
    (haff : ∀ u : Fin 4 → ℂ, u 0 ≠ 0 → eval u (surface d R) = 0 →
      ∃ i, eval u (pderiv i (surface d R)) ≠ 0) :
    IsSmoothHypersurface (surface d R) := by
  refine ⟨d, by omega, surface_homogeneous hd hR, fun u hu he => ?_⟩
  by_cases hw : u 0 = 0
  · exact surface_regular_at_infinity hd R u hu hw
  · exact haff u hw he

def infinityNormal : Fin 4 → ℂ := fun i => if i = 0 then 1 else 0

theorem infinityNormal_ne : infinityNormal ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [infinityNormal] at hh

theorem surface_section (d : ℕ) (R : MvPolynomial (Fin 4) ℂ) :
    hyperplaneSection (surface d R) infinityNormal =
      {u : Fin 4 → ℂ | u ≠ 0 ∧ u 0 = 0 ∧ u 1 ^ d + u 2 ^ d = 0} := by
  ext u
  simp only [hyperplaneSection, Set.mem_ofPred_eq, infinityNormal]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hw : u 0 = 0 <;> simp [surface, hw]

def vertex : Fin 4 → ℂ := fun i => if i = 3 then 1 else 0

theorem vertex_mem {d : ℕ} (hd : 3 ≤ d) (R : MvPolynomial (Fin 4) ℂ) :
    vertex ∈ hypersurfaceCone (surface d R) := by
  have hn : vertex ≠ 0 := by
    intro h
    have hh := congrFun h 3
    simp [vertex] at hh
  refine ⟨hn, ?_⟩
  have hpos : d ≠ 0 := by omega
  simp [surface, vertex, zero_pow hpos]

end Surfaces

end OMA.S_mo_446395

/-! ## Pasting two paths with a bounded cost at the joining time -/

open scoped ENNReal NNReal

namespace OMA.S_mo_446395

/-- Potential function controlling distances along the glued path. -/
noncomputable def potF (u : unitInterval) : ℝ :=
  2 * Real.pi * (u : ℝ) + (if (u : ℝ) ≤ 1 / 2 then 0 else Real.pi)

lemma fsDist_le_pi {ι : Type} [Fintype ι] (z w : ι → ℂ) : fsDist z w ≤ Real.pi := by
  unfold fsDist
  exact Real.arccos_le_pi _

lemma potF_mono {s t : unitInterval} (hst : s ≤ t) : potF s ≤ potF t := by
  have hst' : (s : ℝ) ≤ t := hst
  have h2 : 2 * Real.pi * (s : ℝ) ≤ 2 * Real.pi * t :=
    mul_le_mul_of_nonneg_left hst' (by positivity)
  unfold potF
  split_ifs <;> linarith [Real.pi_pos]

lemma potF_bound (s t : unitInterval) : potF t - potF s ≤ 3 * Real.pi := by
  have ht : (t : ℝ) ≤ 1 := unitInterval.le_one t
  have hs : (0 : ℝ) ≤ s := unitInterval.nonneg s
  have h1 : 2 * Real.pi * (t : ℝ) ≤ 2 * Real.pi * 1 :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : 0 ≤ 2 * Real.pi * (s : ℝ) := mul_nonneg (by positivity) hs
  unfold potF
  split_ifs <;> linarith [Real.pi_pos]

lemma key_bound {ι : Type} [Fintype ι] {o x y : ι → ℂ} (a : Path o x) (b : Path o y)
    (ha : ∀ s t : unitInterval, fsDist (a t) (a s) ≤ Real.pi * |(t : ℝ) - (s : ℝ)|)
    (hb : ∀ s t : unitInterval, fsDist (b t) (b s) ≤ Real.pi * |(t : ℝ) - (s : ℝ)|)
    (s t : unitInterval) (hst : s ≤ t) :
    fsDist ((a.symm.trans b) t) ((a.symm.trans b) s) ≤ potF t - potF s := by
  have hst' : (s : ℝ) ≤ t := hst
  have hmul : 2 * Real.pi * (s : ℝ) ≤ 2 * Real.pi * t :=
    mul_le_mul_of_nonneg_left hst' (by positivity)
  simp only [Path.trans_apply, potF]
  split_ifs
  · simp only [Path.symm_apply]
    refine (ha _ _).trans (le_of_eq ?_)
    simp only [unitInterval.coe_symm_eq]
    rw [abs_of_nonpos (by linarith)]
    ring
  · exfalso
    linarith
  · refine (fsDist_le_pi _ _).trans ?_
    linarith [Real.pi_pos]
  · refine (hb _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]
    ring

theorem pasted_bound {ι : Type} [Fintype ι] (S : Set (ι → ℂ)) (o : ι → ℂ)
    (h : ∀ x ∈ S, ∃ γ : Path o x, (∀ t, γ t ∈ S) ∧
     ∀ s t : unitInterval, fsDist (γ t) (γ s) ≤ Real.pi * |(t : ℝ) - (s : ℝ)|) :
    innerDiam S ≤ ENNReal.ofReal (3 * Real.pi) := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  obtain ⟨a, haS, ha⟩ := h x hx
  obtain ⟨b, hbS, hb⟩ := h y hy
  have hmem : ∀ t, (a.symm.trans b) t ∈ S := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.symm_apply]
      exact haS _
    · exact hbS _
  refine iInf₂_le_of_le (a.symm.trans b) hmem ?_
  refine iSup_le fun m => iSup_le fun u => iSup_le fun hu => ?_
  calc
    ∑ i ∈ Finset.range m,
        ENNReal.ofReal (fsDist ((a.symm.trans b) (u (i + 1))) ((a.symm.trans b) (u i)))
        ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (potF (u (i + 1)) - potF (u i)) :=
          Finset.sum_le_sum fun i _ =>
            ENNReal.ofReal_le_ofReal (key_bound a b ha hb _ _ (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, (potF (u (i + 1)) - potF (u i))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ =>
            sub_nonneg.2 (potF_mono (hu (Nat.le_succ i)))).symm
    _ = ENNReal.ofReal (potF (u m) - potF (u 0)) := by
          congr 1
          exact Finset.sum_range_sub (fun i => potF (u i)) m
    _ ≤ ENNReal.ofReal (3 * Real.pi) := ENNReal.ofReal_le_ofReal (potF_bound _ _)

end OMA.S_mo_446395

/-! ## Lifting arcs to the prescribed representatives on the cone -/

open scoped ENNReal NNReal

namespace OMA.S_mo_446395

def fan (d : ℕ) := {u : Fin 4 → ℂ | u ≠ 0 ∧ u 0 = 0 ∧ u 1 ^ d + u 2 ^ d = 0}

noncomputable def ray (a b : ℂ) (t : ℝ) : Fin 4 → ℂ :=
  ![0, (Real.sin t : ℂ) * a, (Real.sin t : ℂ) * b, (Real.cos t : ℂ)]

lemma ray0 (a b : ℂ) (x : ℝ) : ray a b x 0 = 0 := by simp [ray]

lemma ray1 (a b : ℂ) (x : ℝ) : ray a b x 1 = (Real.sin x : ℂ) * a := by simp [ray]

lemma ray2 (a b : ℂ) (x : ℝ) : ray a b x 2 = (Real.sin x : ℂ) * b := by simp [ray]

lemma ray3 (a b : ℂ) (x : ℝ) : ray a b x 3 = (Real.cos x : ℂ) := by simp [ray]

lemma herm_ray (a b : ℂ) (x y : ℝ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∨ (Real.sin x = 0 ∧ Real.sin y = 0)) :
    herm (ray a b x) (ray a b y) = ((Real.cos (x - y) : ℝ) : ℂ) := by
  have hs : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
  have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  simp only [herm, Fin.sum_univ_four, ray0, ray1, ray2, ray3, star_mul', hs, star_zero]
  rcases h with h | ⟨h1, h2⟩
  · have hn' : ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, h, Complex.ofReal_one]
    rw [Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((Real.sin x : ℂ) * (Real.sin y : ℂ)) * ha
      + ((Real.sin x : ℂ) * (Real.sin y : ℂ)) * hb
      + ((Real.sin x : ℂ) * (Real.sin y : ℂ)) * hn'
  · have this : (Real.sin x : ℂ) = 0 := by rw [h1, Complex.ofReal_zero]
    rw [Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((Real.sin y : ℂ) * (star a * a + star b * b) - (Real.sin y : ℂ)) * this

lemma hnorm_ray (a b : ℂ) (x : ℝ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∨ Real.sin x = 0) :
    hermNorm (ray a b x) = 1 := by
  have hsum : ∑ i, ‖ray a b x i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_four, ray0, ray1, ray2, ray3, norm_zero, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rcases h with h | h
    · linear_combination (Real.sin x) ^ 2 * h + Real.sin_sq_add_cos_sq x
    · linear_combination (Real.sin x * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 1)) * h + Real.sin_sq_add_cos_sq x
  unfold hermNorm
  rw [hsum, Real.sqrt_one]

lemma herm_smul (p q : ℂ) (z w : Fin 4 → ℂ) :
    herm (p • z) (q • w) = star p * q * herm z w := by
  unfold herm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma hermNorm_smul (p : ℂ) (z : Fin 4 → ℂ) : hermNorm (p • z) = ‖p‖ * hermNorm z := by
  unfold hermNorm
  rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma fsDist_smul (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (z w : Fin 4 → ℂ) :
    fsDist (p • z) (q • w) = fsDist z w := by
  unfold fsDist
  rw [herm_smul, hermNorm_smul, hermNorm_smul, norm_mul, norm_mul, norm_star,
    mul_mul_mul_comm,
    mul_div_mul_left _ _ (mul_ne_zero (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hq))]

theorem ray_arc {d : ℕ} (_hd : 3 ≤ d) (a b c : ℂ) (θ : ℝ)
    (hc : c ≠ 0) (ht : 0 ≤ θ) (hp : θ ≤ Real.pi / 2)
    (hn : ‖a‖^2 + ‖b‖^2 = 1 ∨ θ = 0) (hf : a^d + b^d = 0) :
    ∃ γ : Path vertex (c • ray a b θ), (∀ t, γ t ∈ fan d) ∧
     ∀ s t : unitInterval, fsDist (γ t) (γ s) ≤ Real.pi * |(t : ℝ) - (s : ℝ)| := by
  have hcond : ∀ r : ℝ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∨ Real.sin (r * θ) = 0 := by
    intro r
    rcases hn with h | h
    · exact Or.inl h
    · right; simp [h]
  have hcond2 : ∀ r q : ℝ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∨
      (Real.sin (r * θ) = 0 ∧ Real.sin (q * θ) = 0) := by
    intro r q
    rcases hn with h | h
    · exact Or.inl h
    · right; simp [h]
  let f : ℝ → Fin 4 → ℂ := fun r => Complex.exp ((r : ℂ) * Complex.log c) • ray a b (r * θ)
  have hray : Continuous fun r : ℝ => ray a b (r * θ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [ray] <;> fun_prop
  have hfc : Continuous f := by
    have h1 : Continuous fun r : ℝ => Complex.exp ((r : ℂ) * Complex.log c) := by fun_prop
    exact h1.smul hray
  have hE : ∀ r : ℝ, Complex.exp ((r : ℂ) * Complex.log c) ≠ 0 :=
    fun r => Complex.exp_ne_zero _
  refine ⟨{ toFun := fun t => f t,
            continuous_toFun := hfc.comp continuous_subtype_val,
            source' := ?_, target' := ?_ }, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [f, ray, vertex]
  · simp [f, Complex.exp_log hc]
  · intro t
    show f t ∈ fan d
    have hr : ray a b ((t : ℝ) * θ) ≠ 0 := by
      intro h0
      have h1 := herm_ray a b ((t : ℝ) * θ) ((t : ℝ) * θ) (hcond2 t t)
      rw [h0] at h1
      simp [herm] at h1
    refine ⟨?_, ?_, ?_⟩
    · exact smul_ne_zero (hE _) hr
    · simp [f, ray0]
    · simp only [f, Pi.smul_apply, smul_eq_mul, ray1, ray2]
      simp only [mul_pow, ← mul_add, hf, mul_zero]
  · intro s t
    show fsDist (f t) (f s) ≤ _
    rw [show fsDist (f t) (f s) = fsDist (ray a b ((t : ℝ) * θ)) (ray a b ((s : ℝ) * θ)) from
      fsDist_smul _ _ (hE _) (hE _) _ _]
    unfold fsDist
    rw [herm_ray a b _ _ (hcond2 t s), hnorm_ray a b _ (hcond (t : ℝ)),
      hnorm_ray a b _ (hcond (s : ℝ)), mul_one, div_one, Complex.norm_real, Real.norm_eq_abs]
    have ht0 := unitInterval.nonneg t
    have ht1 := unitInterval.le_one t
    have hs0 := unitInterval.nonneg s
    have hs1 := unitInterval.le_one s
    have hδ : |(t : ℝ) * θ - (s : ℝ) * θ| ≤ Real.pi / 2 := by
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) ht, mul_nonneg ht0 ht]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht, mul_nonneg hs0 ht]
    have hcos : 0 ≤ Real.cos ((t : ℝ) * θ - (s : ℝ) * θ) :=
      Real.cos_nonneg_of_mem_Icc (abs_le.1 hδ)
    rw [abs_of_nonneg hcos, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]
    rw [show (t : ℝ) * θ - (s : ℝ) * θ = ((t : ℝ) - s) * θ by ring, abs_mul, abs_of_nonneg ht]
    nlinarith [mul_nonneg (abs_nonneg ((t : ℝ) - s)) (by linarith : (0:ℝ) ≤ Real.pi - θ),
      abs_nonneg ((t : ℝ) - s), Real.pi_pos]

end OMA.S_mo_446395

/-! ## Uniform intrinsic diameter bound for the section at infinity -/

open scoped ENNReal

namespace OMA.S_mo_446395

theorem ray_decomp (d : ℕ) (hd : 3 ≤ d) (z : Fin 4 → ℂ) (hz : z ∈ fan d) :
    ∃ (a b c : ℂ) (θ : ℝ), c ≠ 0 ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
    (‖a‖^2 + ‖b‖^2 = 1 ∨ θ = 0) ∧ a^d + b^d = 0 ∧ z = c • ray a b θ := by
  obtain ⟨hne, h0, hd0⟩ := hz
  by_cases h12 : z 1 = 0 ∧ z 2 = 0
  · obtain ⟨h1, h2⟩ := h12
    have h3 : z 3 ≠ 0 := by
      intro h3
      apply hne
      funext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    refine ⟨0, 0, z 3, 0, h3, le_rfl, by positivity, Or.inr rfl, ?_, ?_⟩
    · have : d ≠ 0 := by omega
      simp [zero_pow this]
    · funext i
      fin_cases i <;> simp [ray, h0, h1, h2]
  · have hr2pos : 0 < ‖z 1‖^2 + ‖z 2‖^2 := by
      rcases not_and_or.mp h12 with h | h
      · have := pow_pos (norm_pos_iff.mpr h) 2
        nlinarith [sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]
      · have := pow_pos (norm_pos_iff.mpr h) 2
        nlinarith [sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]
    set r := Real.sqrt (‖z 1‖^2 + ‖z 2‖^2) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hr2pos
    have hrsq : r^2 = ‖z 1‖^2 + ‖z 2‖^2 := Real.sq_sqrt hr2pos.le
    set n := ‖z 3‖ with hn
    have hn0 : 0 ≤ n := norm_nonneg _
    set R := Real.sqrt (r^2 + n^2) with hR
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hRsq : R^2 = r^2 + n^2 := Real.sq_sqrt (by positivity)
    have hx0 : 0 ≤ n / R := div_nonneg hn0 hRpos.le
    have hx1 : n / R ≤ 1 := by
      rw [div_le_one hRpos]
      nlinarith [sq_nonneg r]
    set θ := Real.arccos (n / R) with hθ
    have hcos : Real.cos θ = n / R := Real.cos_arccos (by linarith) hx1
    have hsin : Real.sin θ = r / R := by
      rw [hθ, Real.sin_arccos]
      have : (r / R)^2 = 1 - (n / R)^2 := by
        rw [div_pow, div_pow, eq_sub_iff_add_eq, ← add_div,
          div_eq_one_iff_eq (pow_pos hRpos 2).ne']
        linarith
      rw [← this, Real.sqrt_sq (div_nonneg hrpos.le hRpos.le)]
    set c : ℂ := if z 3 = 0 then (R : ℂ) else z 3 / ((n / R : ℝ) : ℂ) with hc
    have hcnorm : ‖c‖ = R := by
      by_cases h3 : z 3 = 0
      · rw [hc, if_pos h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      · rw [hc, if_neg h3, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        have : n ≠ 0 := norm_ne_zero_iff.mpr h3
        field_simp
        exact hn.symm
    have hcc : c * (Real.cos θ : ℂ) = z 3 := by
      rw [hcos]
      by_cases h3 : z 3 = 0
      · have : n = 0 := by simp [hn, h3]
        rw [h3, this]
        simp
      · rw [hc, if_neg h3]
        apply div_mul_cancel₀
        exact Complex.ofReal_ne_zero.mpr (div_pos (norm_pos_iff.mpr h3) hRpos).ne'
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcnorm
      linarith
    set k := c * (Real.sin θ : ℂ) with hk
    have hknorm : ‖k‖ = r := by
      rw [hk, norm_mul, hcnorm, Complex.norm_real, Real.norm_eq_abs, hsin,
        abs_of_nonneg (div_nonneg hrpos.le hRpos.le)]
      field_simp
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, norm_zero] at hknorm
      linarith
    refine ⟨z 1 / k, z 2 / k, c, θ, hc0, Real.arccos_nonneg _,
      Real.arccos_le_pi_div_two.mpr hx0, Or.inl ?_, ?_, ?_⟩
    · rw [norm_div, norm_div, hknorm, div_pow, div_pow, ← add_div, ← hrsq,
        div_self (pow_pos hrpos 2).ne']
    · rw [div_pow, div_pow, ← add_div, hd0, zero_div]
    · funext i
      fin_cases i
      · show z 0 = c * 0
        rw [h0, mul_zero]
      · show z 1 = c * ((Real.sin θ : ℂ) * (z 1 / k))
        rw [← mul_assoc, ← hk]
        field_simp
      · show z 2 = c * ((Real.sin θ : ℂ) * (z 2 / k))
        rw [← mul_assoc, ← hk]
        field_simp
      · show z 3 = c * (Real.cos θ : ℂ)
        exact hcc.symm

theorem fan_bound (d : ℕ) (hd : 3 ≤ d) :
    innerDiam (fan d) ≤ ENNReal.ofReal (3 * Real.pi) := by
  apply pasted_bound _ vertex
  intro z hz
  obtain ⟨a,b,c,θ,hc,ht,hp,hn,hf,rfl⟩ := ray_decomp d hd z hz
  exact ray_arc hd a b c θ hc ht hp hn hf

end OMA.S_mo_446395

/-! ## A uniform number of colors for separated nets on the sphere -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

abbrev Vec := EuclideanSpace ℂ (Fin 3)

private lemma pick_net (A : Set Vec) (ha : IsCompact A) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset Vec, (∀ v ∈ T, v ∈ A) ∧ ∀ x ∈ A, ∃ v ∈ T, ‖x - v‖ < r := by
  classical
  obtain ⟨t, hs, hf, hc⟩ := finite_approx_of_totallyBounded ha.totallyBounded r hr
  refine ⟨hf.toFinset, fun v hv => hs (by simpa using hv), fun x hx => ?_⟩
  obtain ⟨v, hv, h⟩ := Set.mem_iUnion₂.mp (hc hx)
  exact ⟨v, by simpa using hv, by simpa [mem_ball, dist_eq_norm] using h⟩

/-- A fixed cover of a ball controls, after rescaling, the number of nearby centers. -/
private lemma nearby (T : Finset Vec)
    (ht : ∀ x ∈ closedBall (0 : Vec) 64, ∃ v ∈ T, ‖x - v‖ < 1 / 3)
    {r : ℝ} (hr : 0 < r) (s : Finset Vec)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ ‖x - y‖)
    (p : Vec) (hp : ∀ x ∈ s, ‖x - p‖ < 64*r) : s.card ≤ T.card := by
  classical
  let f (x : Vec) := r⁻¹ • (x - p)
  have he (x : Vec) (hx : x ∈ s) : ∃ v ∈ T, ‖f x - v‖ < 1 / 3 := by
    apply ht
    rw [mem_closedBall, dist_zero_right]
    simp only [f, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [inv_mul_le_iff₀ hr]
    exact (hp x hx).le.trans_eq (mul_comm _ _)
  choose! g hg hdist using he
  refine Finset.card_le_card_of_injOn g hg ?_
  intro x hx y hy hxy
  by_contra hn
  have h := hdist x hx
  rw [hxy] at h
  have hsmall : ‖f x - f y‖ < 1 := by
    have := norm_sub_le_norm_sub_add_norm_sub (f x) (g y) (f y)
    rw [norm_sub_rev (g y)] at this
    linarith [hdist y hy]
  simp only [f, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr] at hsmall
  rw [inv_mul_lt_iff₀ hr, mul_one] at hsmall
  exact hsmall.not_ge (hs x hx y hy hn)

/-- A finite family of layers with uniform separation in each layer. -/
theorem layers_exist :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℝ, 0 < r →
      ∃ V : ℕ → Finset Vec,
        (∀ i, ∀ v ∈ V i, ‖v‖ = 1) ∧
        (∀ i, ∀ v ∈ V i, ∀ w ∈ V i, v ≠ w → 64*r ≤ ‖v-w‖) ∧
        ∀ x : Vec, ‖x‖ = 1 → ∃ i < K, ∃ v ∈ V i, ‖x-v‖ < 2*r := by
  classical
  obtain ⟨T, -, ht⟩ := pick_net _ (isCompact_closedBall (0 : Vec) 64)
    (show (0:ℝ) < 1/3 by norm_num)
  let K := T.card + 1
  refine ⟨K, Nat.succ_pos _, fun r hr => ?_⟩
  obtain ⟨A, hA, hc⟩ := pick_net _ (isCompact_sphere (0 : Vec) 1) hr
  have aux (a : Finset Vec) (ha : a ⊆ A) :
      ∃ (s : Finset Vec) (c : Vec → ℕ), s ⊆ a ∧
        (∀ x ∈ s, c x < K) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ ‖x-y‖ ∧ (c x = c y → 64*r ≤ ‖x-y‖)) ∧
        ∀ x ∈ a, ∃ y ∈ s, ‖x-y‖ < r := by
    clear ha
    induction a using Finset.induction_on with
    | empty => exact ⟨∅, fun _ => 0, by simp⟩
    | @insert p a hpa ih =>
      obtain ⟨s,c,hs,hk,hd,hn⟩ := ih
      by_cases h : ∃ y ∈ s, ‖p-y‖ < r
      · refine ⟨s, c, hs.trans (Finset.subset_insert _ _), hk, hd, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact hn x hx
      push Not at h
      have hps : p ∉ s := fun hp => hpa (hs hp)
      let close := s.filter (fun y => ‖y-p‖ < 64*r)
      have hclose : close.card ≤ T.card :=
        nearby T ht hr close (fun x hx y hy hxy =>
          (hd x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy).1)
          p (fun y hy => (Finset.mem_filter.mp hy).2)
      obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := close.image c) (t := Finset.range K)
        (by rw [Finset.card_range]; exact lt_of_le_of_lt (Finset.card_image_le.trans hclose) (Nat.lt_succ_self _))
      let b := Function.update c p i
      have hb (x : Vec) (hx : x ∈ s) : b x = c x :=
        Function.update_of_ne (show x ≠ p from fun he => hps (he ▸ hx)) _ _
      have bp : b p = i := Function.update_self _ _ _
      have sep (x : Vec) (hx : x ∈ s) :
          r ≤ ‖p-x‖ ∧ (b p = b x → 64*r ≤ ‖p-x‖) := by
        refine ⟨h x hx, fun he => ?_⟩
        rw [bp, hb x hx] at he
        rw [norm_sub_rev]
        exact le_of_not_gt fun hlt => hi' (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx,hlt⟩, he.symm⟩)
      refine ⟨insert p s, b, Finset.insert_subset_insert p hs, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [bp]; exact Finset.mem_range.mp hi
        · rw [hb x hx]; exact hk x hx
      · intro x hx0 y hy0 hxy
        rcases Finset.mem_insert.mp hx0 with rfl | hx
        · exact sep y ((Finset.mem_insert.mp hy0).resolve_left (Ne.symm hxy))
        rcases Finset.mem_insert.mp hy0 with rfl | hy
        · rw [norm_sub_rev]
          exact ⟨(sep x hx).1, fun he => (sep x hx).2 he.symm⟩
        · rw [hb x hx, hb y hy]
          exact hd x hx y hy hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self _ _, by simpa⟩
        obtain ⟨y,hy,hy'⟩ := hn x hx
        exact ⟨y,Finset.mem_insert_of_mem hy,hy'⟩
  obtain ⟨s,c,hs,hk,hd,hn⟩ := aux A (Finset.Subset.refl _)
  refine ⟨fun i => s.filter (fun x => c x = i), ?_, ?_, ?_⟩
  · intro i v hv
    simpa [mem_sphere] using hA v (hs (Finset.mem_filter.mp hv).1)
  · intro i v hv w hw hne
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := Finset.mem_filter.mp hw
    exact (hd v hv w hw hne).2 (hv'.trans hw'.symm)
  · intro x hx
    obtain ⟨v,hv,hv'⟩ := hc x (by simpa [mem_sphere] using hx)
    obtain ⟨w,hw,hw'⟩ := hn v hv
    refine ⟨c w,hk w hw,w,Finset.mem_filter.mpr ⟨hw,rfl⟩,?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub x v w]

end OMA.S_mo_446395

end

/-! ## Tangent disks, separation and the cost of one detour -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

def wall (r t : ℝ) (v : Vec) : Set Vec :=
  {x | ⟪v,x⟫ = t ∧ ‖x - t • v‖ ≤ 8*r}

lemma wall_compact (r t : ℝ) (v : Vec) : IsCompact (wall r t v) := by
  have he : wall r t v = {x | ⟪v,x⟫ = t} ∩ closedBall (t • v) (8*r) := by
    ext x; simp [wall, dist_eq_norm]
  rw [he]
  exact IsCompact.inter_left (isCompact_closedBall _ _) (isClosed_eq (by fun_prop) continuous_const)

lemma wall_inner (v x : Vec) (hv : ‖v‖ = 1) (t : ℝ) :
    ‖x - t • v‖ ^ 2 = ‖x‖^2 - 2*t*⟪v,x⟫ + t^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x v,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma wall_norm {v x : Vec} {r t : ℝ} (hv : ‖v‖ = 1) (ht : 1/2 ≤ t)
    (hx : x ∈ wall r t v) : ‖x‖ ≤ t + 64*r^2 := by
  have hh := wall_inner v x hv t
  rw [hx.1] at hh
  have hl := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
  have hh' : ‖x‖^2 ≤ t^2 + 64*r^2 := by nlinarith
  by_contra! h
  have hi : t + 64*r^2 ≥ 0 := by positivity
  have := pow_lt_pow_left₀ h hi (by decide : (2:ℕ) ≠ 0)
  nlinarith [mul_nonneg (show 0 ≤ t-1/2 by linarith) (sq_nonneg r),sq_nonneg (r^2)]

lemma wall_separate {v w x : Vec} {r t : ℝ} (hr : 0 < r) (ht : 1/2 ≤ t)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : 64*r ≤ ‖v-w‖)
    (hx : x ∈ wall r t w) : ⟪v,x⟫ < t := by
  by_contra! hi
  have h := wall_inner w x hw t
  rw [hx.1] at h
  have hvx : ‖x - t • v‖ ≤ ‖x - t • w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [wall_inner v x hv, h]
    nlinarith
  have hdist := norm_sub_le_norm_sub_add_norm_sub (t • v) x (t • w)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t),
    norm_sub_rev (t • v)] at hdist
  nlinarith [hx.2]

lemma proj_le {v : Vec} (hv : ‖v‖ = 1) (x : Vec) : ⟪v,x⟫ ≤ ‖x‖ := by
  simpa [hv] using real_inner_le_norm v x

lemma pick_direction {r : ℝ} (_hr : 0 < r) {q : Vec} (hq : 0 < ‖q‖) (h1 : ‖q‖ ≤ 1)
    {K : ℕ} {V : ℕ → Finset Vec}
    (hc : ∀ x : Vec, ‖x‖ = 1 → ∃ i < K, ∃ v ∈ V i, ‖x-v‖ < 2*r) :
    ∃ i < K, ∃ v ∈ V i, ‖q-‖q‖ • v‖ < 2*r := by
  have h : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hq.ne']
  obtain ⟨i,hi,v,hv,hv'⟩ := hc _ h
  refine ⟨i,hi,v,hv,?_⟩
  have he : ‖q‖ • (‖q‖⁻¹ • q - v) = q - ‖q‖ • v := by
    rw [smul_sub, smul_inv_smul₀ hq.ne']
  rw [← he, norm_smul, Real.norm_eq_abs, abs_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hv'

lemma detour {r t : ℝ} {v q : Vec} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hq : 1/2 ≤ ‖q‖) (ht : t + 64*r^2 ≤ ‖q‖)
    (hnear : ‖q-‖q‖ • v‖ < 2*r) :
    t < ⟪v,q⟫ ∧ ∀ x : Vec, ⟪v,x⟫ = t → x ∉ wall r t v → r ≤ ‖x-q‖ := by
  constructor
  · have hh := pow_lt_pow_left₀ hnear (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [wall_inner _ _ hv] at hh
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 64*r^2 ≤ ‖q‖ - ⟪v,q⟫ by linarith)
      (norm_nonneg q), mul_le_mul_of_nonneg_right hq (sq_nonneg r)]
  intro x hx hnot
  have he : ‖x - t • v‖ ≤ ‖x - ‖q‖ • v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [wall_inner _ _ hv, wall_inner _ _ hv, hx]
    nlinarith [sq_nonneg (t-‖q‖)]
  by_contra! h
  exact hnot ⟨hx, by linarith [norm_sub_le_norm_sub_add_norm_sub x q (‖q‖ • v)]⟩

end OMA.S_mo_446395

end

/-! ## Euclidean coordinates on the affine chart -/

noncomputable section

namespace OMA.S_mo_446395

def lift3 (x : Vec) : Fin 4 → ℂ := ![1, x 0, x 1, x 2]

def tail3 (u : Fin 4 → ℂ) : Vec := WithLp.toLp 2 ![u 1, u 2, u 3]

def chart3 (u : Fin 4 → ℂ) : Vec := (u 0)⁻¹ • tail3 u

lemma lift3_chart {u : Fin 4 → ℂ} (hw : u 0 ≠ 0) : lift3 (chart3 u) = (u 0)⁻¹ • u := by
  funext i
  fin_cases i <;> simp [lift3, chart3, tail3, hw]

@[simp] lemma chart3_lift (x : Vec) : chart3 (lift3 x) = x := by
  ext i
  fin_cases i <;> simp [chart3, lift3, tail3]

lemma tail3_cont : Continuous tail3 := by
  unfold tail3
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma chart3_norm {u : Fin 4 → ℂ} (_hw : u 0 ≠ 0) :
    ‖chart3 u‖ = ‖tail3 u‖ / ‖u 0‖ := by
  rw [chart3, norm_smul, norm_inv, div_eq_inv_mul]

lemma nonzero_tail {u : Fin 4 → ℂ} (hu : u ≠ 0) (hw : u 0 = 0) : 0 < ‖tail3 u‖ := by
  refine norm_pos_iff.mpr ?_
  intro h
  apply hu
  have h0 := congrArg (fun v : Vec => v 0) h
  have h1 := congrArg (fun v : Vec => v 1) h
  have h2 := congrArg (fun v : Vec => v 2) h
  simp [tail3] at h0 h1 h2
  funext i
  fin_cases i <;> simp [hw, h0, h1, h2]

lemma chart_step_eq {u v : Fin 4 → ℂ} (hu : u 0 ≠ 0) (hv : v 0 ≠ 0) :
    chartStep 0 v u = ‖chart3 u - chart3 v‖ := by
  rw [chartStep, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_succ, chart3, tail3, hu, hv, div_eq_inv_mul]

lemma chart3_ball {u : Fin 4 → ℂ} (h : ‖tail3 u‖ ≤ ‖u 0‖) :
    hermNorm u ≤ Real.sqrt 2 * ‖u 0‖ := by
  have h0 := norm_nonneg (u 0)
  have ht0 := norm_nonneg (tail3 u)
  have hsq : ‖tail3 u‖ ^ 2 ≤ ‖u 0‖ ^ 2 := pow_le_pow_left₀ ht0 h 2
  have ht : ‖tail3 u‖ ^ 2 = ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [tail3, Fin.sum_univ_three]
  rw [show Real.sqrt 2 * ‖u 0‖ = Real.sqrt (2 * ‖u 0‖ ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h0]]
  unfold hermNorm
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_four]
  linarith

end OMA.S_mo_446395

end

/-! ## Homogeneous representatives and polynomial separation -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

open MvPolynomial Filter Topology
abbrev Form := MvPolynomial (Fin 4) ℂ

/-- Polynomial functions on the affine chart with a homogeneous representative. -/
def Rep (f : Vec → ℂ) : Prop :=
  ∃ (n : ℕ) (P : Form), P.IsHomogeneous n ∧ ∀ x, eval (lift3 x) P = f x

lemma rep_const (c : ℂ) : Rep (fun _ => c) :=
  ⟨0, C c, isHomogeneous_C _ _, fun _ => eval_C _⟩

lemma Rep.add {f g : Vec → ℂ} (hf : Rep f) (hg : Rep g) : Rep (fun x => f x + g x) := by
  obtain ⟨n,P,hP,he⟩ := hf
  obtain ⟨m,Q,hQ,hq⟩ := hg
  have hp := hP.mul ((isHomogeneous_X ℂ (0 : Fin 4)).pow m)
  have hr := ((isHomogeneous_X ℂ (0 : Fin 4)).pow n).mul hQ
  rw [one_mul] at hp hr
  refine ⟨_,_,hp.add hr, fun x => ?_⟩
  simp only [map_add, map_mul, map_pow, he, hq, eval_X]
  simp [lift3]

lemma Rep.mul {f g : Vec → ℂ} (hf : Rep f) (hg : Rep g) : Rep (fun x => f x * g x) := by
  obtain ⟨n,P,hP,he⟩ := hf
  obtain ⟨m,Q,hQ,hq⟩ := hg
  exact ⟨_,_,hP.mul hQ, fun x => by rw [map_mul, he, hq]⟩

lemma Rep.pow {f : Vec → ℂ} (hf : Rep f) (m : ℕ) : Rep (fun x => f x ^ m) := by
  obtain ⟨n,P,hP,he⟩ := hf
  exact ⟨_,_,hP.pow m, fun x => by rw [map_pow, he]⟩

lemma Rep.cont {f : Vec → ℂ} (hf : Rep f) : Continuous f := by
  obtain ⟨n,P,-,he⟩ := hf
  have hl : Continuous lift3 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [lift3] <;> fun_prop
  rw [← funext he]
  exact (P.continuous_eval).comp hl

lemma rep_inner (v : Vec) : Rep (fun x => inner ℂ v x) := by
  have h (i : Fin 3) : Rep (fun x : Vec => x i * star (v i)) := by
    apply Rep.mul _ (rep_const _)
    refine ⟨1, X i.succ, isHomogeneous_X _ _, fun x => ?_⟩
    fin_cases i <;> simp [lift3]
  have he : (fun x => inner ℂ v x) =
      fun x : Vec => x 0 * star (v 0) + x 1 * star (v 1) + x 2 * star (v 2) := by
    funext x
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  rw [he]
  exact ((h 0).add (h 1)).add (h 2)

lemma separator {S : Set Vec} (hs : IsCompact S) (hne : S.Nonempty)
    {t : ℝ} (ht : 0 < t) (v : Vec) (h : ∀ x ∈ S, ⟪v,x⟫ < t) :
    ∃ g : Vec → ℂ, Rep g ∧ (∀ x ∈ S, ‖g x‖ < 1) ∧
      ∀ x, ⟪v,x⟫ = t → 1 ≤ ‖g x‖ := by
  let l := fun x => inner ℂ v x
  have hc : Continuous l := by unfold l; fun_prop
  have he (x : Vec) : (l x).re = ⟪v,x⟫ := by
    simp only [l, PiLp.inner_apply, Complex.re_sum]
    rfl
  let f := fun x => ‖l x‖^2 / (t - ⟪v,x⟫)
  have hf : ContinuousOn f S := (hc.norm.pow 2).continuousOn.div
    (by fun_prop) (fun x hx => (sub_pos.mpr (h x hx)).ne')
  obtain ⟨y,hy,hmax⟩ := hs.exists_isMaxOn hne hf
  let R := |f y| + 1
  have hr : 0 < R := by unfold R; positivity
  let g := fun x => ((↑(R + t) : ℂ)⁻¹) * ((R : ℂ) + l x)
  refine ⟨g, (rep_const _).mul ((rep_const _).add (rep_inner v)), ?_, ?_⟩
  · intro x hx
    have hh : ‖l x‖^2 < 2*R * (t - ⟪v,x⟫) := by
      apply (div_lt_iff₀ (sub_pos.mpr (h x hx))).mp
      change f x < _
      exact (hmax hx).trans_lt (by dsimp [R]; linarith [le_abs_self (f y), abs_nonneg (f y)])
    have ht' : 0 < R + t := by positivity
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    rw [inv_mul_lt_iff₀ ht', mul_one]
    apply lt_of_pow_lt_pow_left₀ 2 ht'.le
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, he]
    nlinarith
  · intro x hx
    have ht' : 0 < R + t := by positivity
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    rw [le_inv_mul_iff₀ ht', mul_one]
    simpa [he, hx] using Complex.re_le_norm ((R : ℂ) + l x)

lemma peak {S : Set Vec} (hs : IsCompact S) (hne : S.Nonempty)
    {t : ℝ} (ht : 0 < t) (v : Vec) (h : ∀ x ∈ S, ⟪v,x⟫ < t)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ g : Vec → ℂ, Rep g ∧ (∀ x ∈ S, ‖g x‖ < δ) ∧
      ∀ x, ⟪v,x⟫ = t → M ≤ ‖g x‖ := by
  obtain ⟨f,hf,hsml,hbig⟩ := separator hs hne ht v h
  obtain ⟨y,hy,hmax⟩ := hs.exists_isMaxOn hne hf.cont.norm.continuousOn
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hsml y hy)
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (div_pos hδ hM))).exists
  refine ⟨_, (rep_const (M:ℂ)).mul (hf.pow k), ?_, ?_⟩
  · intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, norm_pow,
      mul_comm, ← lt_div_iff₀ hM]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (hmax hx) k) hk
  · intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, norm_pow]
    exact le_mul_of_one_le_right hM.le (one_le_pow₀ (hbig x hx))

end OMA.S_mo_446395

end

/-! ## Adding one disk at a time in order of increasing radius -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

def level (r : ℝ) (i : ℕ) : ℝ := 1/2 + (128 * (i:ℝ) + 64)*r^2
def pad (r : ℝ) (p : ℕ × Vec) := wall r (level r p.1) p.2
def shell (r : ℝ) (s : Finset (ℕ × Vec)) := ⋃ p ∈ s, pad r p

lemma level_min (r : ℝ) (i : ℕ) : 1/2 ≤ level r i :=
  le_add_of_nonneg_right (by positivity)

lemma level_gap {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : i < j) :
    level r i + 64*r^2 < level r j := by
  have hc : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast h
  unfold level
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

lemma barrier {r : ℝ} (hr : 0 < r) (s : Finset (ℕ × Vec))
    (hu : ∀ p ∈ s, ‖p.2‖ = 1)
    (hd : ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p ≠ q → 64*r ≤ ‖p.2 - q.2‖)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    ∃ f : Vec → ℂ, Rep f ∧ (∀ x, ‖x‖ ≤ 1/4 → ‖f x‖ < δ) ∧
      ∀ x ∈ shell r s, L < ‖f x‖ := by
  classical
  induction s using Finset.strongInductionOn generalizing δ L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨_, rep_const 0, fun x _ => by simpa, by simp [shell]⟩
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image Prod.fst h
    let a := s.erase p
    have ha : a ⊆ s := Finset.erase_subset _ _
    obtain ⟨f,hf,hsmall,hlarge⟩ := ih a (Finset.erase_ssubset hp)
      (fun q hq => hu q (ha hq)) (fun q hq z hz => hd q (ha hq) z (ha hz))
      (show 0 < δ / 2 by positivity) (show 0 < L + δ by positivity)
    let E := closedBall (0 : Vec) (1/4) ∪ shell r a
    have he : IsCompact E := (isCompact_closedBall _ _).union
      (a.isCompact_biUnion (fun _ _ => wall_compact _ _ _))
    have hne : E.Nonempty := ⟨0, Or.inl (mem_closedBall_self (by norm_num))⟩
    have hsep : ∀ x ∈ E, ⟪p.2,x⟫ < level r p.1 := by
      intro x hx
      rcases hx with hx | hx
      · rw [mem_closedBall, dist_zero_right] at hx
        linarith [proj_le (hu p hp) x, level_min r p.1]
      obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp hx
      rcases (hmax q (ha hq)).lt_or_eq with hlt | heq
      · exact (proj_le (hu p hp) x).trans_lt
          ((wall_norm (hu q (ha hq)) (level_min r q.1) hx).trans_lt (level_gap hr hlt))
      · have heq' : q.1 = p.1 := heq
        unfold pad at hx
        rw [heq'] at hx
        exact wall_separate hr (level_min _ _) (hu p hp) (hu q (ha hq))
          (hd p hp q (ha hq) heq'.symm (Finset.mem_erase.mp hq).1.symm) hx
    obtain ⟨B,hB⟩ := (show IsCompact (pad r p) from wall_compact _ _ _).exists_bound_of_continuousOn
      hf.cont.continuousOn
    obtain ⟨g,hg,hge,hgp⟩ := peak he hne (show 0 < level r p.1 by linarith [level_min r p.1])
      p.2 hsep (show 0 < δ/2 by positivity) (show 0 < L + |B| + 1 by positivity)
    refine ⟨_, hf.add hg, ?_, ?_⟩
    · intro x hx
      have hh := hge x (Or.inl (by simpa [mem_closedBall] using hx))
      exact (norm_add_le _ _).trans_lt (by linarith [hsmall x hx])
    intro x hx
    obtain ⟨q,hq,hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases hqp : q = p
    · subst q
      have hh := norm_sub_norm_le (g x) (f x + g x)
      rw [show g x - (f x + g x) = -f x by abel, norm_neg] at hh
      linarith [hgp x hx.1, hB x hx, le_abs_self B]
    · have hxa : x ∈ shell r a := Set.mem_iUnion₂.mpr ⟨q,Finset.mem_erase.mpr ⟨hqp,hq⟩,hx⟩
      have hh := norm_sub_norm_le (f x) (f x + g x)
      rw [show f x - (f x + g x) = -g x by abel, norm_neg] at hh
      linarith [hlarge x hxa, hge x (Or.inr hxa)]

end OMA.S_mo_446395

end

/-! ## Assembling an ordered partition by induction -/

namespace OMA.S_mo_446395

theorem collect_samples (f : unitInterval → Vec) (e : unitInterval) (h : ℝ)
    (s : ℕ → ℝ) (m : ℕ)
    (hend : ‖f e‖ = s m)
    (hstep : ∀ i < m, ∀ b ≤ e, ‖f b‖ = s (i+1) →
      ∃ a : unitInterval, a ≤ b ∧ ‖f a‖ = s i ∧
        ∃ c : unitInterval, a ≤ c ∧ c ≤ b ∧ h ≤ ‖f c - f b‖) :
    ∃ (n : ℕ) (u : ℕ → unitInterval), Monotone u ∧ u n = e ∧
      (m : ℝ)*h ≤ ∑ j ∈ Finset.range n, ‖f (u j) - f (u (j+1))‖ := by
  induction m generalizing e with
  | zero =>
    exact ⟨0, fun _ => e, monotone_const, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨a, hae, ha, c, hac, hce, hc⟩ :=
      hstep m (Nat.lt_succ_self m) e le_rfl hend
    obtain ⟨n, u, hu, hun, hsum⟩ := ih a ha
      (fun i hi b hb hfb => hstep i (by omega) b (le_trans hb hae) hfb)
    have hle : ∀ j ≤ n, u j ≤ a := fun j hj => hun ▸ hu hj
    obtain ⟨v, hv⟩ : ∃ v : ℕ → unitInterval,
        v = fun j => if j ≤ n then u j else if j = n+1 then c else e := ⟨_, rfl⟩
    have hv1 : ∀ j ≤ n, v j = u j := by
      intro j hj
      rw [hv]
      exact if_pos hj
    have h1 : v (n+1) = c := by
      rw [hv]
      dsimp only
      rw [if_neg (by omega), if_pos rfl]
    have h2 : v (n+1+1) = e := by
      rw [hv]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨n+1+1, v, ?_, h2, ?_⟩
    · rw [hv]
      apply monotone_nat_of_le_succ
      intro j
      split_ifs <;> first
        | omega
        | exact hu (by omega)
        | exact le_trans (hle _ (by omega)) hac
        | exact le_trans (hle _ (by omega)) (le_trans hac hce)
        | exact hce
        | exact le_rfl
    · have hs : ∑ j ∈ Finset.range n, ‖f (v j) - f (v (j+1))‖
          = ∑ j ∈ Finset.range n, ‖f (u j) - f (u (j+1))‖ :=
        Finset.sum_congr rfl (fun j hj => by
          have := Finset.mem_range.mp hj
          rw [hv1 j (by omega), hv1 (j+1) (by omega)])
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hs, hv1 n le_rfl, h1, h2, hun]
      have := norm_nonneg (f a - f c)
      push_cast
      linarith

end OMA.S_mo_446395

/-! ## Fitting arbitrarily many costly blocks inside the unit ball -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

def radius (r : ℝ) (K i : ℕ) : ℝ := 1/2 + 128 * (i:ℝ) * (K:ℝ) * r^2

lemma parameters (L : ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ (m : ℕ) (r : ℝ), 0 < r ∧ radius r K m ≤ 1 ∧ L ≤ (m : ℝ)*r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|L| * 1024 * K)
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  refine ⟨n^2, 1/(1024 * (K:ℝ) * n), by positivity, ?_, ?_⟩
  · unfold radius
    push_cast
    field_simp
    linarith
  · push_cast
    apply (le_abs_self L).trans
    field_simp
    linarith

def Long (f : Vec → ℂ) (L : ℝ) : Prop :=
  ∀ (γ : unitInterval → Vec) (e : unitInterval), ContinuousOn γ (Icc 0 e) →
    ‖γ 0‖ ≤ 1/4 → ‖γ e‖ = 1 → (∀ t ≤ e, ‖f (γ t)‖ ≤ 16) →
    ∃ (n : ℕ) (u : ℕ → unitInterval), Monotone u ∧ u n ≤ e ∧
      L ≤ ∑ j ∈ Finset.range n, ‖γ (u j) - γ (u (j+1))‖

lemma large_blocks (L : ℝ) {K m : ℕ} {r : ℝ} (hr : 0 < r)
    (hmax : radius r K m ≤ 1) (hm : L ≤ (m:ℝ)*r)
    (V : ℕ → Finset Vec) (hu : ∀ i, ∀ v ∈ V i, ‖v‖ = 1)
    (hc : ∀ x : Vec, ‖x‖ = 1 → ∃ i < K, ∃ v ∈ V i, ‖x-v‖ < 2*r)
    (f : Vec → ℂ)
    (hb : ∀ i < m, ∀ j < K, ∀ v ∈ V j,
      ∀ x ∈ wall r (level r (i*K+j)) v, 16 < ‖f x‖) : Long f L := by
  intro γ e hγ hzero hone hs
  have hmin (i : ℕ) : 1/2 ≤ radius r K i :=
    le_add_of_nonneg_right (by positivity)
  have he : (0 : unitInterval) ≤ e := bot_le
  obtain ⟨b,hb',hbe⟩ := intermediate_value_Icc he hγ.norm
    (show radius r K m ∈ Icc ‖γ 0‖ ‖γ e‖ from ⟨by linarith [hmin m], by linarith⟩)
  have step : ∀ i < m, ∀ z ≤ b, ‖γ z‖ = radius r K (i+1) →
      ∃ a : unitInterval, a ≤ z ∧ ‖γ a‖ = radius r K i ∧
        ∃ c : unitInterval, a ≤ c ∧ c ≤ z ∧ r ≤ ‖γ c - γ z‖ := by
    intro i hi z hz hze
    have hz0 : (0 : unitInterval) ≤ z := bot_le
    have hze' : z ≤ e := hz.trans hb'.2
    have hmon (i j : ℕ) (hij : i ≤ j) : radius r K i ≤ radius r K j := by
      unfold radius
      gcongr
    have hnorm : ‖γ z‖ ≤ 1 := hze.le.trans ((hmon _ _ hi).trans hmax)
    have hpos : 1/2 ≤ ‖γ z‖ := hze ▸ hmin _
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hz0
      (hγ.norm.mono (Icc_subset_Icc_right hze'))
      (show radius r K i ∈ Icc ‖γ 0‖ ‖γ z‖ from
        ⟨by linarith [hmin i], (hmon _ _ (Nat.le_succ i)).trans hze.ge⟩)
    obtain ⟨j,hj,v,hv,hv'⟩ := pick_direction hr (by linarith : 0 < ‖γ z‖) hnorm hc
    let t := level r (i*K+j)
    have ht : t + 64*r^2 ≤ ‖γ z‖ := by
      have hh : (j:ℝ) + 1 ≤ K := by exact_mod_cast hj
      rw [hze]
      unfold t radius level
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]
    have hl : ⟪v,γ a⟫ ≤ t := by
      refine (proj_le (hu j v hv) _).trans ?_
      change ‖γ a‖ = radius r K i at ha'
      rw [ha']
      unfold t radius level
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg r)]
    obtain ⟨ht',hd⟩ := detour hr (hu j v hv) hpos ht hv'
    have hcont : ContinuousOn (fun s => ⟪v,γ s⟫) (Icc a z) :=
      continuousOn_const.inner (hγ.mono (Icc_subset_Icc ha.1 hze'))
    obtain ⟨c,hc',hce⟩ := intermediate_value_Icc ha.2 hcont
      (show t ∈ Icc ⟪v,γ a⟫ ⟪v,γ z⟫ from ⟨hl,ht'.le⟩)
    refine ⟨a,ha.2,ha',c,hc'.1,hc'.2,hd _ hce ?_⟩
    exact fun h => (hb i hi j hj v hv _ h).not_ge (hs c (hc'.2.trans hze'))
  obtain ⟨n,u,hu',hun,hsum⟩ := collect_samples γ b r (radius r K) m hbe step
  exact ⟨n,u,hu',hun.le.trans hb'.2,hm.trans hsum⟩

theorem long_polynomial (L : ℝ) :
    ∃ f : Vec → ℂ, Rep f ∧ (∀ x, ‖x‖ ≤ 1/4 → ‖f x‖ < 1) ∧ Long f L := by
  classical
  obtain ⟨K,hK,hl⟩ := layers_exist
  obtain ⟨m,r,hr,hmax,hm⟩ := parameters L hK
  obtain ⟨V,hu,hd,hc⟩ := hl r hr
  let s := (Finset.range (m*K)).biUnion fun i => (V (i%K)).image fun v => (i,v)
  have hs (p : ℕ × Vec) (hp : p ∈ s) : p.2 ∈ V (p.1%K) := by
    obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact hv
  have hsep : ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p ≠ q → 64*r ≤ ‖p.2 - q.2‖ := by
    intro p hp q hq he hne
    have hq' := hs q hq
    rw [← he] at hq'
    exact hd _ _ (hs p hp) _ hq' (fun h => hne (Prod.ext he h))
  obtain ⟨f,hf,hsmall,hlarge⟩ := barrier hr s (fun p hp => hu _ _ (hs p hp)) hsep
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 16 by norm_num)
  refine ⟨f,hf,hsmall,large_blocks L hr hmax hm V hu hc f ?_⟩
  intro i hi j hj v hv x hx
  have hmem : (i*K+j,v) ∈ s := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i*K+j,Finset.mem_range.mpr ?_,Finset.mem_image.mpr ⟨v,?_,rfl⟩⟩
    · exact lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : i*K+j < (i+1)*K)
        (Nat.mul_le_mul_right K hi)
    · simpa [Nat.add_comm (i*K), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj] using hv
  exact hlarge x (Set.mem_iUnion₂.mpr ⟨_,hmem,hx⟩)

end OMA.S_mo_446395

end

/-! ## First exit from the chart ball along a cone path -/

namespace OMA.S_mo_446395

open Set

lemma chart_prefix {p : Fin 4 → ℂ} (γ : Path p vertex)
    (hne : ∀ t, γ t ≠ 0) (hw : p 0 = 1) (hp : ‖chart3 p‖ ≤ 1/4) :
    ∃ e : unitInterval, ContinuousOn (fun t => chart3 (γ t)) (Icc 0 e) ∧
      (∀ t ≤ e, γ t 0 ≠ 0 ∧ ‖tail3 (γ t)‖ ≤ ‖γ t 0‖) ∧ ‖chart3 (γ e)‖ = 1 := by
  set g : ℝ → ℝ := fun y => ‖tail3 (γ.extend y)‖ - ‖γ.extend y 0‖ with hgdef
  have hgc : Continuous g := by
    have h1 : Continuous fun y => γ.extend y := γ.continuous_extend
    exact (continuous_norm.comp (tail3_cont.comp h1)).sub
      (continuous_norm.comp ((continuous_apply 0).comp h1))
  have hg : ∀ t : unitInterval, g t = ‖tail3 (γ t)‖ - ‖γ t 0‖ := by
    intro t
    simp only [hgdef, Path.extend_extends']
  have h0 : g 0 < 0 := by
    have h1 := chart3_norm (u := p) (by rw [hw]; norm_num)
    rw [h1, hw] at hp
    simp only [hgdef, Path.extend_zero, hw]
    norm_num at hp ⊢
    linarith
  have hv0 : vertex 0 = 0 := by simp [vertex]
  have hvne : vertex ≠ 0 := by
    intro h
    have := congrFun h 3
    simp [vertex] at this
  have h1 : 0 < g 1 := by
    have := nonzero_tail hvne hv0
    simp only [hgdef, Path.extend_one, hv0, norm_zero, sub_zero]
    exact this
  set S : Set ℝ := {y | g y = 0} ∩ Icc 0 1 with hS
  have hSc : IsCompact S :=
    isCompact_Icc.inter_left (isClosed_eq hgc continuous_const)
  have hSne : S.Nonempty := by
    have hmem : (0 : ℝ) ∈ Icc (g 0) (g 1) := ⟨h0.le, h1.le⟩
    obtain ⟨y, hy, hgy⟩ :=
      intermediate_value_Icc (zero_le_one' ℝ) hgc.continuousOn hmem
    exact ⟨y, hgy, hy⟩
  obtain ⟨x, hx, hxmin⟩ := hSc.exists_isLeast hSne
  set e : unitInterval := ⟨x, hx.2⟩ with he
  have hle : ∀ t : unitInterval, (t : ℝ) ≤ x → g t ≤ 0 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hmem : (0 : ℝ) ∈ Icc (g 0) (g t) := ⟨h0.le, hcon.le⟩
    obtain ⟨s, hs, hgs⟩ :=
      intermediate_value_Icc t.2.1 hgc.continuousOn hmem
    have hxs : x ≤ s := hxmin ⟨hgs, ⟨hs.1, hs.2.trans t.2.2⟩⟩
    have hst : s = t := le_antisymm hs.2 (ht.trans hxs)
    rw [hst] at hgs
    linarith
  have hnz : ∀ t : unitInterval, (t : ℝ) ≤ x → γ t 0 ≠ 0 ∧ ‖tail3 (γ t)‖ ≤ ‖γ t 0‖ := by
    intro t ht
    have h2 := hle t ht
    rw [hg t] at h2
    refine ⟨?_, by linarith⟩
    intro h0'
    have := nonzero_tail (hne t) h0'
    rw [h0', norm_zero] at h2
    linarith
  refine ⟨e, ?_, ?_, ?_⟩
  · have hcont0 : Continuous fun t : unitInterval => γ t 0 :=
      (continuous_apply 0).comp γ.continuous
    have hct : Continuous fun t : unitInterval => tail3 (γ t) :=
      tail3_cont.comp γ.continuous
    have : ContinuousOn (fun t : unitInterval => (γ t 0)⁻¹ • tail3 (γ t)) (Icc 0 e) := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ hcont0.continuousOn ?_) hct.continuousOn
      intro t ht
      exact (hnz t ht.2).1
    simpa [chart3] using this
  · intro t ht
    exact hnz t ht
  · have hge : g x = 0 := hx.1
    have hee : (e : ℝ) = x := rfl
    have h3 := hg e
    rw [hee, hge] at h3
    have hne0 := (hnz e le_rfl).1
    rw [chart3_norm hne0]
    have hpos : 0 < ‖γ e 0‖ := norm_pos_iff.mpr hne0
    have : ‖tail3 (γ e)‖ = ‖γ e 0‖ := by linarith
    rw [this, div_self hpos.ne']

end OMA.S_mo_446395

/-! ## Changing representatives on a projective line -/

namespace OMA.S_mo_446395

open MvPolynomial

lemma hom_eval_smul {n : ℕ} {P : MvPolynomial (Fin 4) ℂ} (h : P.IsHomogeneous n)
    (u : Fin 4 → ℂ) (c : ℂ) :
    eval (c • u) P = c ^ n * eval u P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hs]
  ring

lemma affine_reg {d : ℕ} {P : MvPolynomial (Fin 4) ℂ} (h : P.IsHomogeneous d)
    (ha : ∀ u : Fin 4 → ℂ, u 0 = 1 → eval u P = 0 →
      ∃ i, i ≠ (0 : Fin 4) ∧ eval u (pderiv i P) ≠ 0) :
    ∀ u : Fin 4 → ℂ, u 0 ≠ 0 → eval u P = 0 →
      ∃ i, eval u (pderiv i P) ≠ 0 := by
  intro u hu hP
  have hu' : ((u 0)⁻¹ • u) 0 = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hu]
  have hP' : eval ((u 0)⁻¹ • u) P = 0 := by
    rw [hom_eval_smul h, hP, mul_zero]
  obtain ⟨i, -, hi⟩ := ha _ hu' hP'
  refine ⟨i, fun h0 => hi ?_⟩
  rw [hom_eval_smul (h.pderiv (i := i)), h0, mul_zero]

end OMA.S_mo_446395

/-! ## Finite-dimensionality of the algebra of restrictions to critical points -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

open MvPolynomial
def crit (F : Form) := {u : Fin 4 → ℂ | u 0 = 1 ∧ ∀ i, i ≠ (0 : Fin 4) → eval u (pderiv i F) = 0}

/-- Reduce the image of every polynomial to one of bounded degree by replacing pure powers. -/
lemma reduce_degree {A : Type} [CommRing A] [Algebra ℂ A] (φ : Form →ₐ[ℂ] A) (d : ℕ)
    (h : ∀ i : Fin 4, ∃ (k : ℕ) (Q : Form), k ≤ d ∧ Q.totalDegree < k ∧
      φ (X i ^ k) = φ Q) (P : Form) :
    φ P ∈ (restrictTotalDegree (Fin 4) ℂ (4*d)).map φ.toLinearMap := by
  suffices hh : ∀ n : ℕ, ∀ T : Form, T.totalDegree ≤ n →
      φ T ∈ (restrictTotalDegree (Fin 4) ℂ (4*d)).map φ.toLinearMap from
    hh _ _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT
    rw [← T.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ (fun s hs => ?_)
    have hsn : s.degree ≤ n := (le_totalDegree hs).trans hT
    by_cases hsmall : s.degree ≤ 4*d
    · refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
      rw [mem_restrictTotalDegree]
      exact (totalDegree_monomial_le _ _).trans hsmall
    have hex : ∃ i, d < s i := by
      by_contra! hle
      apply hsmall
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
      linarith [hle 0, hle 1, hle 2, hle 3]
    obtain ⟨i,hi⟩ := hex
    obtain ⟨k,Q,hk,hQ,he⟩ := h i
    let t := s - Finsupp.single i k
    have ht : t + Finsupp.single i k = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hk.trans hi.le))
    have htdeg : t.degree + k = s.degree := by
      rw [← ht, map_add, Finsupp.degree_single]
    let U := monomial t (coeff s T) * Q
    have hu : U.totalDegree < n := by
      have hh : (monomial t (coeff s T)).totalDegree ≤ t.degree := totalDegree_monomial_le _ _
      exact lt_of_le_of_lt (totalDegree_mul _ _) (by omega)
    have heq : φ (monomial s (coeff s T)) = φ U := by
      rw [show monomial s (coeff s T) = monomial t (coeff s T) * X i ^ k by
        rw [← monomial_add_single, ht], map_mul, he]
      exact (map_mul φ _ _).symm
    rw [heq]
    exact ih _ hu _ le_rfl

theorem reduce_finite (S : Set (Fin 4 → ℂ)) (d : ℕ)
    (h : ∀ i : Fin 4, ∃ (k : ℕ) (Q : Form), k ≤ d ∧ Q.totalDegree < k ∧
      ∀ u ∈ S, u i ^ k = eval u Q) : S.Finite := by
  classical
  let φ : Form →ₐ[ℂ] (S → ℂ) := aeval (fun i (u : S) => u.val i)
  have he (P : Form) (u : S) : φ P u = eval u.val P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      have hi : φ (X i) u = u.val i := by simp [φ]
      simp only [map_mul, Pi.mul_apply, hp, hi, eval_X]
  have hφ : ∀ i : Fin 4, ∃ (k : ℕ) (Q : Form), k ≤ d ∧ Q.totalDegree < k ∧
      φ (X i ^ k) = φ Q := by
    intro i
    obtain ⟨k,Q,hk,hQ,hh⟩ := h i
    refine ⟨k,Q,hk,hQ,?_⟩
    funext u
    rw [he, he, map_pow, eval_X, hh _ u.property]
  let V := restrictTotalDegree (Fin 4) ℂ (4*d)
  let g : V →ₗ[ℂ] φ.range := φ.rangeRestrict.toLinearMap.comp V.subtype
  have hsurj : Function.Surjective g := by
    rintro ⟨f,P,rfl⟩
    obtain ⟨Q,hQ,hq⟩ := Submodule.mem_map.mp (reduce_degree φ d hφ P)
    exact ⟨⟨Q,hQ⟩, Subtype.ext hq⟩
  have : Module.Finite ℂ φ.range := Module.Finite.of_surjective g hsurj
  let ev : S → (φ.range →ₐ[ℂ] ℂ) :=
    fun u => (Pi.evalAlgHom ℂ (fun _ : S => ℂ) u).comp φ.range.val
  have hinj : Function.Injective ev := by
    intro u v huv
    apply Subtype.ext
    funext i
    have ht : φ (X i) u = φ (X i) v := DFunLike.congr_fun huv (φ.rangeRestrict (X i))
    rw [he, he, eval_X, eval_X] at ht
    exact ht
  exact Set.finite_coe_iff.mp (Finite.of_injective ev hinj)

end OMA.S_mo_446395

end

/-! ## The three pure powers forced by the affine critical equations -/

namespace OMA.S_mo_446395

open MvPolynomial

theorem critical_finite {d : ℕ} (hd : 3 ≤ d) {R : Form} (hR : R.IsHomogeneous (d - 2)) :
    (crit (surface d R)).Finite := by
  have hd0 : (d : ℂ) ≠ 0 := by
    norm_cast
    omega
  have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by
    norm_cast
    omega

  apply reduce_finite _ d
  intro i
  fin_cases i
  · refine ⟨1, 1, by omega, by simp, ?_⟩
    intro u hu
    have h0 : u 0 = 1 := hu.1
    simp [h0]
  · refine ⟨d - 1, C (-((d : ℂ)⁻¹)) * pderiv 1 R, by omega, ?_, ?_⟩
    · have := ((hR.pderiv (i := 1)).C_mul (-((d : ℂ)⁻¹))).totalDegree_le
      omega
    · intro u hu
      have hh := hu.2 1 (by decide)
      have h0 : u 0 = 1 := hu.1
      simp [surface, h0] at hh
      simp only [map_mul, eval_C]
      field_simp
      linear_combination (norm := ring1!) hh
  · refine ⟨d - 1, C (-((d : ℂ)⁻¹)) * pderiv 2 R, by omega, ?_, ?_⟩
    · have := ((hR.pderiv (i := 2)).C_mul (-((d : ℂ)⁻¹))).totalDegree_le
      omega
    · intro u hu
      have hh := hu.2 2 (by decide)
      have h0 : u 0 = 1 := hu.1
      simp [surface, h0] at hh
      simp only [map_mul, eval_C]
      field_simp
      linear_combination (norm := ring1!) hh
  · refine ⟨d - 2, C (-(((d - 1 : ℕ) : ℂ)⁻¹)) * pderiv 3 R, by omega, ?_, ?_⟩
    · have := ((hR.pderiv (i := 3)).C_mul (-(((d - 1 : ℕ) : ℂ)⁻¹))).totalDegree_le
      omega
    · intro u hu
      have hh := hu.2 3 (by decide)
      have h0 : u 0 = 1 := hu.1
      simp [surface, h0] at hh
      simp only [map_mul, eval_C]
      field_simp
      linear_combination (norm := ring1!) hh

end OMA.S_mo_446395

/-! ## Choosing a regular level with a point near the origin -/

open scoped ENNReal NNReal RealInnerProductSpace
open Set Metric
noncomputable section
namespace OMA.S_mo_446395

open MvPolynomial

/-- Subtracting a multiple of W^d shifts the level without affecting any affine partial. -/
def shiftForm (d : ℕ) (R : Form) (c : ℂ) : Form := R - C c * X 0 ^ (d - 2)

lemma shift_hom {d : ℕ} {R : Form} (hR : R.IsHomogeneous (d - 2)) (c : ℂ) :
    (shiftForm d R c).IsHomogeneous (d - 2) := by
  have hh : (X 0 ^ (d-2) : Form).IsHomogeneous (d-2) := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 4)).pow (d-2)
  exact (homogeneousSubmodule (Fin 4) ℂ (d-2)).sub_mem hR (hh.C_mul c)

lemma shift_eval (d : ℕ) (R : Form) (c : ℂ) {u : Fin 4 → ℂ} (hw : u 0 = 1) :
    eval u (surface d (shiftForm d R c)) = eval u (surface d R) - c := by
  simp [shiftForm, surface, hw]
  ring

lemma shift_regular {d : ℕ} (hd : 3 ≤ d) {R : Form} (hR : R.IsHomogeneous (d - 2))
    (c : ℂ) (hc : c ∉ (fun u => eval u (surface d R)) '' (crit (surface d R))) :
    IsSmoothHypersurface (surface d (shiftForm d R c)) := by
  apply surface_smooth_of_affine hd (shift_hom hR c)
  apply affine_reg (surface_homogeneous hd (shift_hom hR c))
  intro u hu he
  rw [shift_eval d R c hu, sub_eq_zero] at he
  by_contra! h
  refine hc ⟨u, ⟨hu, ?_⟩, he⟩
  intro i hi
  have hp : pderiv i (surface d (shiftForm d R c)) = pderiv i (surface d R) := by
    simp [surface, shiftForm, hi.symm]
  rw [← hp]
  exact h i hi

def highTerm (d : ℕ) (x : Vec) : ℂ := x 0 ^ d + x 1 ^ d + x 2 ^ (d - 1)

lemma highBound (d : ℕ) {x : Vec} (hx : ‖x‖ ≤ 1) : ‖highTerm d x‖ ≤ 3 := by
  have h (i : Fin 3) (n : ℕ) : ‖x i ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le x i).trans hx)
  unfold highTerm
  exact (norm_add_le _ _).trans (by
    linarith [norm_add_le (x 0 ^ d) (x 1 ^ d),h 0 d,h 1 d,h 2 (d-1)])

lemma surface_chart {d : ℕ} {R : Form} (x : Vec) :
    eval (lift3 x) (surface d R) = eval (lift3 x) R + highTerm d x := by
  simp [lift3, surface, highTerm]

/-- At least one of two scalings separates the origin from a nearby point on the first axis. -/
lemma choose_weight {d : ℕ} (hd : 3 ≤ d) (R : Form) :
    ∃ b : ℂ, 1 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 ∧
      ∃ x : Vec, ‖x‖ ≤ 1/4 ∧
        eval (lift3 x) (surface d (C b * R)) ≠ eval (lift3 0) (surface d (C b * R)) := by
  let x : Vec := EuclideanSpace.single 0 (1/4 : ℂ)
  have hx : ‖x‖ ≤ 1/4 := by norm_num [x]
  have h : highTerm d x ≠ highTerm d 0 := by
    have hd0 : d ≠ 0 := by omega
    have hd1 : d - 1 ≠ 0 := by omega
    simp [highTerm, x, zero_pow hd0, zero_pow hd1]
  by_cases he : eval (lift3 x) (surface d (C 1 * R)) = eval (lift3 0) (surface d (C 1 * R))
  · refine ⟨2, by norm_num, by norm_num, x, hx, fun ht => h ?_⟩
    simp only [surface_chart, map_mul, eval_C] at ht he
    linear_combination 2 * he - ht
  · exact ⟨1,by simp,by simp,x,hx,he⟩

lemma regular_point {d : ℕ} (hd : 3 ≤ d) {R : Form} (hR : R.IsHomogeneous (d - 2))
    (hne : ∃ x : Vec, ‖x‖ ≤ 1/4 ∧
      eval (lift3 x) (surface d R) ≠ eval (lift3 0) (surface d R)) :
    ∃ x : Vec, ‖x‖ ≤ 1/4 ∧ eval (lift3 x) (surface d R) ∉
      (fun u => eval u (surface d R)) '' (crit (surface d R)) := by
  let g (x : Vec) := eval (lift3 x) (surface d R)
  have hg : Rep g := ⟨_,_,surface_homogeneous hd hR, fun _ => rfl⟩
  have hi : (g '' closedBall (0 : Vec) (1/4)).Infinite := by
    apply (isPreconnected_closedBall.image g hg.cont.continuousOn).infinite_of_nontrivial
    obtain ⟨x,hx,hx'⟩ := hne
    exact ⟨g x,⟨x, by simpa [mem_closedBall] using hx, rfl⟩,g 0,
      ⟨0,mem_closedBall_self (by norm_num),rfl⟩,hx'⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := hi.exists_notMem_finite
    ((critical_finite hd hR).image (fun u => eval u (surface d R)))
  exact ⟨y,by simpa [mem_closedBall] using hy,hy'⟩

theorem realize {f : Vec → ℂ} (hf : Rep f) (hsmall : ∀ x, ‖x‖ ≤ 1/4 → ‖f x‖ < 1) :
    ∃ (d : ℕ) (R : Form) (x : Vec), 3 ≤ d ∧ R.IsHomogeneous (d-2) ∧
      IsSmoothHypersurface (surface d R) ∧ ‖x‖ ≤ 1/4 ∧ eval (lift3 x) (surface d R) = 0 ∧
      ∀ y, ‖y‖ ≤ 1 → eval (lift3 y) (surface d R) = 0 → ‖f y‖ ≤ 16 := by
  obtain ⟨n,P,hP,he⟩ := hf
  let d := n+3
  have hd : 3 ≤ d := by omega
  obtain ⟨b,hb,hb',hne⟩ := choose_weight hd (P * X 0)
  let R : Form := C b * (P * X 0)
  have hR : R.IsHomogeneous (d-2) :=
    ((hP.mul (isHomogeneous_X ℂ (0 : Fin 4))).C_mul b)
  obtain ⟨x,hx,hcrit⟩ := regular_point hd hR hne
  let c := eval (lift3 x) (surface d R)
  have hg (y : Vec) : eval (lift3 y) (surface d R) = b * f y + highTerm d y := by
    rw [surface_chart]
    simp only [R, map_mul,eval_C,he,eval_X]
    simp [lift3]
  have hc : ‖c‖ ≤ 5 := by
    unfold c
    rw [hg]
    refine (norm_add_le _ _).trans ?_
    have hi := mul_le_mul hb' (hsmall x hx).le (norm_nonneg _) (by norm_num)
    rw [norm_mul]
    linarith [highBound d (show ‖x‖ ≤ 1 by linarith)]
  refine ⟨d,shiftForm d R c,x,hd,shift_hom hR c,shift_regular hd hR c hcrit,hx,?_,?_⟩
  · rw [shift_eval d R c (show lift3 x 0 = 1 by rfl),sub_self]
  intro y hy hy'
  rw [shift_eval d R c (show lift3 y 0 = 1 by rfl),sub_eq_zero,hg] at hy'
  have hu : b * f y = c - highTerm d y := eq_sub_of_add_eq hy'
  have hl := le_mul_of_one_le_left (norm_nonneg (f y)) hb
  rw [← norm_mul, hu] at hl
  linarith [norm_sub_le c (highTerm d y), highBound d hy]

end OMA.S_mo_446395

end

/-! ## Pulling the affine partitions back to the cone -/

namespace OMA.S_mo_446395

open MvPolynomial Set

theorem lift_partitions {L : ℝ} {f : Vec → ℂ} (hl : Long f (2*L))
    {d : ℕ} {P : Form} (hP : P.IsHomogeneous d)
    (hb : ∀ y, ‖y‖ ≤ 1 → eval (lift3 y) P = 0 → ‖f y‖ ≤ 16)
    {x : Vec} (hx : ‖x‖ ≤ 1/4) :
    HasChartPartitions (hypersurfaceCone P) (lift3 x) vertex 0 L := by
  intro γ hS
  have hne : ∀ t, γ t ≠ 0 := fun t => (hS t).1
  have hw : lift3 x 0 = 1 := by simp [lift3]
  have hp : ‖chart3 (lift3 x)‖ ≤ 1/4 := by simpa using hx
  obtain ⟨e, hcont, hgood, hend⟩ := chart_prefix γ hne hw hp
  have h0 : ‖chart3 (γ 0)‖ ≤ 1/4 := by
    rw [γ.source]; exact hp
  have hbd : ∀ t ≤ e, ‖f (chart3 (γ t))‖ ≤ 16 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hgood t ht
    apply hb
    · rw [chart3_norm h1]
      exact (div_le_one (norm_pos_iff.mpr h1)).mpr h2
    · rw [lift3_chart h1, hom_eval_smul hP, (hS t).2, mul_zero]
  obtain ⟨n, u, hmono, hun, hsum⟩ :=
    hl (fun t => chart3 (γ t)) e hcont h0 hend hbd
  refine ⟨n, u, hmono, ?_, ?_⟩
  · intro i hi
    have hie : u i ≤ e := le_trans (hmono hi) hun
    obtain ⟨h1, h2⟩ := hgood (u i) hie
    exact ⟨h1, chart3_ball h2⟩
  · have hle : ∀ i ∈ Finset.range n, u i ≤ e ∧ u (i+1) ≤ e := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      exact ⟨le_trans (hmono (le_of_lt hi')) hun,
        le_trans (hmono (Nat.succ_le_of_lt hi')) hun⟩
    have heq : ∑ i ∈ Finset.range n, chartStep 0 (γ (u (i + 1))) (γ (u i))
        = ∑ i ∈ Finset.range n, ‖chart3 (γ (u i)) - chart3 (γ (u (i+1)))‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha, hb'⟩ := hle i hi
      exact chart_step_eq (hgood _ ha).1 (hgood _ hb').1
    rw [heq]
    exact hsum

end OMA.S_mo_446395

/-! ## The counterexamples in projective dimension three -/

open scoped ENNReal NNReal
namespace OMA.S_mo_446395

theorem unbounded_surfaces : ¬ Claim := by
  apply refute_of_witnesses ⟨3 * Real.pi, by positivity⟩
  intro B
  obtain ⟨f,hf,hsmall,hl⟩ := long_polynomial (2*((B:ℝ)+1))
  obtain ⟨d,R,x,hd,hR,hreg,hx,hzero,hbound⟩ := realize hf hsmall
  have hp : lift3 x ≠ 0 := by
    intro he
    have := congrFun he 0
    simp [lift3] at this
  refine ⟨surface d R, infinityNormal, lift3 x, vertex, hreg, infinityNormal_ne, ?_,
    ⟨hp,hzero⟩,vertex_mem hd R,?_⟩
  · rw [surface_section]
    exact (fan_bound d hd).trans_eq (ENNReal.ofReal_eq_coe_nnreal (by positivity))
  · have hpart := lift_partitions hl (surface_homogeneous hd hR) hbound hx
    refine lt_of_lt_of_le ?_ (innerDist_ge_of_chart_partitions _ _ _ _ _ hpart)
    rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith

end OMA.S_mo_446395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446395.main) :=
  OMA.S_mo_446395.unbounded_surfaces
