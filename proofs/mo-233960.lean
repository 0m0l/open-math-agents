import OMAStatements.S_mo_233960

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_233960.Aux

def Δ (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ s}

lemma Δ_closed (d : ℕ) (s : ℝ) : IsClosed (Δ d s) := by
  have h1 : IsClosed {t : Fin d → ℝ | ∀ i, 0 ≤ t i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin d → ℝ | ∑ i, t i ≤ s} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma Δ_sub (d : ℕ) (s : ℝ) : Δ d s ⊆ Icc 0 (fun _ => s) := by
  intro t ⟨h0, h1⟩
  refine ⟨fun i => h0 i, fun i => ?_⟩
  calc t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    _ ≤ s := h1

lemma Δ_compact (d : ℕ) (s : ℝ) : IsCompact (Δ d s) :=
  isCompact_Icc.of_isClosed_subset (Δ_closed d s) (Δ_sub d s)

lemma Δ_empty (d : ℕ) {s : ℝ} (hs : s < 0) : Δ d s = ∅ := by
  ext t; simp only [Δ, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro h0
  exact lt_of_lt_of_le hs (Finset.sum_nonneg fun i _ => h0 i)

lemma cons_mem_Δ {d : ℕ} {s a : ℝ} {y : Fin d → ℝ} :
    (Fin.cons a y : Fin (d+1) → ℝ) ∈ Δ (d+1) s ↔ 0 ≤ a ∧ y ∈ Δ d (s - a) := by
  simp only [Δ, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, by linarith⟩

lemma fubini_Δ (d : ℕ) (s : ℝ) (g : (Fin (d+1) → ℝ) → ℝ) (hg : Continuous g) :
    ∫ x in Δ (d+1) s, g x = ∫ a in Icc 0 s, ∫ y in Δ d (s - a), g (Fin.cons a y) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ 0
  have hes : MeasurePreserving e.symm (volume.prod volume) volume := he.symm
  have hsymm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro p; simp [e, MeasurableEquiv.piFinSuccAbove]; rfl
  set W : Set (ℝ × (Fin d → ℝ)) := {p | 0 ≤ p.1 ∧ p.2 ∈ Δ d (s - p.1)} with hWdef
  have hW : e.symm ⁻¹' (Δ (d+1) s) = W := by
    ext p; simp only [Set.mem_preimage, hsymm, cons_mem_Δ]; rfl
  have hWm : MeasurableSet W := by
    rw [← hW]; exact e.symm.measurable (Δ_closed _ _).measurableSet
  have hint : IntegrableOn (g ∘ e.symm) W (volume.prod volume) := by
    rw [← hW, hes.integrableOn_comp_preimage e.symm.measurableEmbedding]
    exact hg.continuousOn.integrableOn_compact (Δ_compact _ _)
  rw [← hes.setIntegral_preimage_emb e.symm.measurableEmbedding, hW,
    ← integral_indicator hWm, integral_prod (W.indicator (fun x => g (e.symm x))) ((integrable_indicator_iff hWm).2 hint),
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext a
  by_cases ha : 0 ≤ a
  · have : (fun y => W.indicator (fun p => g (e.symm p)) (a, y)) =
        (Δ d (s - a)).indicator (fun y => g (Fin.cons a y)) := by
      ext y
      by_cases hy : y ∈ Δ d (s - a)
      · rw [indicator_of_mem hy, indicator_of_mem (show (a, y) ∈ W from ⟨ha, hy⟩), hsymm]
      · rw [indicator_of_notMem hy, indicator_of_notMem]
        exact fun h => hy h.2
    rw [this, integral_indicator (Δ_closed _ _).measurableSet]
    by_cases has : a ≤ s
    · rw [indicator_of_mem (show a ∈ Icc 0 s from ⟨ha, has⟩)]
    · rw [indicator_of_notMem (fun h => has h.2), Δ_empty d (by linarith),
        Measure.restrict_empty, integral_zero_measure]
  · rw [indicator_of_notMem (fun h => ha h.1)]
    have : (fun y => W.indicator (fun p => g (e.symm p)) (a, y)) = fun _ => 0 := by
      ext y; exact indicator_of_notMem (fun h => ha h.1) _
    rw [this, integral_zero]

noncomputable def RHS (d : ℕ) (s c0 e0 C E CE : ℝ) : ℝ :=
  c0 * e0 * s ^ d / (d.factorial : ℝ) + (c0 * E + e0 * C) * s ^ (d+1) / ((d+1).factorial : ℝ)
   + (C * E + CE) * s ^ (d+2) / ((d+2).factorial : ℝ)

lemma poly_int (d : ℕ) (s α β γ : ℝ) :
    ∫ u in (0:ℝ)..s, (α * u ^ d + β * u ^ (d+1) + γ * u ^ (d+2)) =
      α * (s ^ (d+1) / (d+1)) + β * (s ^ (d+2) / (d+2)) + γ * (s ^ (d+3) / (d+3)) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · simp; ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

lemma moment_Δ (d : ℕ) : ∀ (s : ℝ), 0 ≤ s → ∀ (c0 e0 : ℝ) (c e : Fin d → ℝ),
    ∫ t in Δ d s, (c0 + ∑ i, c i * t i) * (e0 + ∑ i, e i * t i) =
      RHS d s c0 e0 (∑ i, c i) (∑ i, e i) (∑ i, c i * e i) := by
  induction d with
  | zero =>
    intro s hs c0 e0 c e
    have : Δ 0 s = univ := by ext t; simp [Δ, hs]
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [volume_pi, Measure.pi_of_empty]; simp
    rw [this, Measure.restrict_univ, integral_unique]
    simp [RHS, Measure.real, hv]
  | succ d ih =>
    intro s hs c0 e0 c e
    rw [fubini_Δ d s _ (by fun_prop)]
    have h1 : ∀ a ∈ Icc (0:ℝ) s, ∫ y in Δ d (s - a),
        (c0 + ∑ i, c i * (Fin.cons a y : Fin (d+1) → ℝ) i) *
          (e0 + ∑ i, e i * (Fin.cons a y : Fin (d+1) → ℝ) i) =
        RHS d (s - a) (c0 + c 0 * a) (e0 + e 0 * a) (∑ i : Fin d, c i.succ) (∑ i : Fin d, e i.succ)
          (∑ i : Fin d, c i.succ * e i.succ) := by
      intro a ha
      rw [← ih (s - a) (by linarith [ha.2]) _ _ (fun i => c i.succ) (fun i => e i.succ)]
      congr 1; ext y
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
    rw [setIntegral_congr_fun measurableSet_Icc h1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs]
    set C := ∑ i : Fin d, c i.succ
    set E := ∑ i : Fin d, e i.succ
    set CE := ∑ i : Fin d, c i.succ * e i.succ
    set f : ℝ → ℝ := fun a => RHS d (s - a) (c0 + c 0 * a) (e0 + e 0 * a) C E CE with hf
    have key : ∫ a in (0:ℝ)..s, f a = ∫ u in (0:ℝ)..s, f (s - u) := by
      rw [intervalIntegral.integral_comp_sub_left]; simp
    rw [key]
    have hF : (d.factorial : ℝ) ≠ 0 := by positivity
    set A := c0 + c 0 * s
    set B := e0 + e 0 * s
    have hpoly : (fun u => f (s - u)) = fun u =>
        (A * B / d.factorial) * u ^ d
        + (-(A * e 0 + B * c 0) / d.factorial + (A * E + B * C) / ((d+1) * d.factorial)) * u ^ (d+1)
        + (c 0 * e 0 / d.factorial - (c 0 * E + e 0 * C) / ((d+1) * d.factorial)
            + (C * E + CE) / ((d+2) * (d+1) * d.factorial)) * u ^ (d+2) := by
      ext u
      simp only [hf, RHS, Nat.factorial_succ, A, B]
      push_cast
      field_simp
      ring
    rw [hpoly, poly_int]
    simp only [RHS, Fin.sum_univ_succ, Nat.factorial_succ, A, B, C, E, CE]
    push_cast
    field_simp
    ring

lemma simplex_eq_std {d : ℕ} (v : Vertices d) :
    simplex v = (fun w : Fin (d+1) → ℝ => ∑ i, w i • v i) '' stdSimplex ℝ (Fin (d+1)) := by
  classical
  have h : Set.range v = (Fintype.linearCombination ℝ v) '' Set.range (fun i => Pi.single i (1:ℝ)) := by
    rw [← Set.range_comp]; congr 1; ext i; simp [Fintype.linearCombination_apply_single]
  rw [simplex, h, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex]
  ext x; simp [Fintype.linearCombination_apply]

def Mv {d : ℕ} (v : Vertices d) : Matrix (Fin d) (Fin d) ℝ := fun i j => v i.succ j - v 0 j

noncomputable def Lv {d : ℕ} (v : Vertices d) : Point d →ₗ[ℝ] Point d := Matrix.toLin' (Mv v).transpose

lemma Lv_apply {d : ℕ} (v : Vertices d) (t : Point d) (j : Fin d) :
    Lv v t j = ∑ l, Mv v l j * t l := by
  simp [Lv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma simplex_eq_image {d : ℕ} (v : Vertices d) :
    simplex v = (fun t => v 0 + Lv v t) '' Δ d 1 := by
  rw [simplex_eq_std]
  ext x; constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    rw [Fin.sum_univ_succ] at hw1
    refine ⟨fun l => w l.succ, ⟨fun l => hw0 _, ?_⟩, ?_⟩
    · linarith [hw0 0]
    · ext j
      have h0 : w 0 = 1 - ∑ l : Fin d, w l.succ := by linarith
      simp only [Pi.add_apply, Lv_apply, Mv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_succ, h0]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      have e : ∑ x : Fin d, w x.succ * v x.succ j = ∑ x : Fin d, v x.succ j * w x.succ :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨Fin.cons (1 - ∑ l, t l) t, ⟨?_, ?_⟩, ?_⟩
    · intro i; refine Fin.cases ?_ (fun l => ?_) i
      · simp; linarith
      · simpa using ht0 l
    · simp [Fin.sum_univ_succ]
    · ext j
      simp only [Pi.add_apply, Lv_apply, Mv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      simp only [mul_comm]
      ring

lemma volume_Δ (d : ℕ) : volume (Δ d 1) = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  have h := moment_Δ d 1 zero_le_one 1 1 0 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_one,
    setIntegral_const, smul_eq_mul] at h
  simp [RHS] at h
  rw [← ENNReal.ofReal_toReal (Δ_compact d 1).measure_lt_top.ne, ← measureReal_def, h, one_div]

lemma volume_simplex {d : ℕ} (v : Vertices d) :
    volume (simplex v) = ENNReal.ofReal (simplexVolume v) := by
  rw [simplex_eq_image]
  have : (fun t => v 0 + Lv v t) '' Δ d 1 = (fun y => v 0 + y) '' (Lv v '' Δ d 1) := by
    rw [Set.image_image]
  rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    volume_Δ, Lv, LinearMap.det_toLin', Matrix.det_transpose, ← ENNReal.ofReal_mul (abs_nonneg _)]
  show _ = ENNReal.ofReal (|Matrix.det (Mv v)| / _)
  congr 1; ring

lemma integral_simplex {d : ℕ} (v : Vertices d) (g : Point d → ℝ) :
    ∫ x in simplex v, g x = |(Mv v).det| * ∫ t in Δ d 1, g (v 0 + Lv v t) := by
  by_cases hdet : (Mv v).det = 0
  · have h0 : volume (simplex v) = 0 := by
      rw [volume_simplex, simplexVolume]
      show ENNReal.ofReal (|Matrix.det (Mv v)| / _) = 0
      simp [hdet]
    rw [setIntegral_measure_zero _ h0, hdet]; simp
  · rw [simplex_eq_image]
    have hdet' : LinearMap.det (Lv v) = (Mv v).det := by
      rw [Lv, LinearMap.det_toLin', Matrix.det_transpose]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (Δ_closed d 1).measurableSet
      (f' := fun _ => LinearMap.toContinuousLinearMap (Lv v))]
    · simp only [smul_eq_mul]
      rw [integral_const_mul]
      congr 1
      rw [← hdet']; rfl
    · intro x _
      exact ((LinearMap.toContinuousLinearMap (Lv v)).hasFDerivAt.const_add (v 0)).hasFDerivWithinAt
    · intro x _ y _ hxy
      have h : Lv v x = Lv v y := add_left_cancel hxy
      have hinj := Matrix.mulVec_injective_of_det_ne_zero
        (M := (Mv v).transpose) (by rwa [Matrix.det_transpose])
      apply hinj
      simpa [Lv, Matrix.toLin'_apply] using h

lemma simplex_moment2 {d : ℕ} (v : Vertices d) (j k : Fin d) :
    ∫ x in simplex v, x j * x k =
      simplexVolume v * (coordinateSum v j * coordinateSum v k + ∑ l, v l j * v l k) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  rw [integral_simplex]
  have : (fun t : Point d => (v 0 + Lv v t) j * (v 0 + Lv v t) k) =
      fun t => (v 0 j + ∑ l, Mv v l j * t l) * (v 0 k + ∑ l, Mv v l k * t l) := by
    ext t; simp [Lv_apply]
  rw [this, moment_Δ d 1 zero_le_one]
  show |(Mv v).det| * _ = |(Mv v).det| / _ * _ / _
  simp only [RHS, Mv, coordinateSum, Fin.sum_univ_succ, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow, Nat.factorial_succ]
  push_cast
  have hF : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma simplex_moment1 {d : ℕ} (v : Vertices d) (j : Fin d) :
    ∫ x in simplex v, x j = simplexVolume v * coordinateSum v j / ((d : ℝ) + 1) := by
  rw [integral_simplex]
  have : (fun t : Point d => (v 0 + Lv v t) j) =
      fun t => (v 0 j + ∑ l, Mv v l j * t l) * (1 + ∑ l, (0 : Fin d → ℝ) l * t l) := by
    ext t; simp [Lv_apply]
  rw [this, moment_Δ d 1 zero_le_one]
  show |(Mv v).det| * _ = |(Mv v).det| / _ * _ / _
  simp only [RHS, Mv, coordinateSum, Fin.sum_univ_succ, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow, Nat.factorial_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  push_cast
  have hF : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma simplex_compact {d : ℕ} (v : Vertices d) : IsCompact (simplex v) :=
  (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)

lemma integral_triang {d n : ℕ} {P : Set (Point d)} {v : Fin n → Vertices d}
    (hT : IsTriangulation P v) (f : Point d → ℝ) (hf : Continuous f) :
    ∫ x in P, f x = ∑ i, ∫ x in simplex (v i), f x := by
  obtain ⟨hP, hd⟩ := hT
  rw [hP, integral_iUnion_ae, tsum_fintype]
  · intro i; exact (simplex_compact (v i)).isClosed.measurableSet.nullMeasurableSet
  · intro i j hij; exact hd i j hij
  · exact hf.continuousOn.integrableOn_compact (isCompact_iUnion fun i => simplex_compact (v i))

lemma part1 {d n : ℕ} {P : Set (Point d)} (hP : (interior P).Nonempty) (v : Fin n → Vertices d)
    (hT : IsTriangulation P v) :
    let V := ∑ i, simplexVolume (v i)
    0 < V ∧ (volume P).toReal = V ∧
    (∀ j : Fin d,
      (∫ x in P, x j) / V =
        (∑ i, simplexVolume (v i) * coordinateSum (v i) j) /
          (V * ((d : ℝ) + 1))) ∧
    (∀ j k : Fin d,
      (∫ x in P, x j * x k) / V =
        (∑ i, simplexVolume (v i) *
          (coordinateSum (v i) j * coordinateSum (v i) k +
            ∑ l, v i l j * v i l k)) /
          (V * ((d : ℝ) + 1) * ((d : ℝ) + 2))) := by
  intro V
  have hvol : (volume P).toReal = V := by
    have h := integral_triang hT (fun _ => (1:ℝ)) continuous_const
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [← measureReal_def, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [measureReal_def, volume_simplex, ENNReal.toReal_ofReal]
    exact div_nonneg (abs_nonneg _) (by positivity)
  have hcomp : IsCompact P := by
    rw [hT.1]; exact isCompact_iUnion fun i => simplex_compact (v i)
  have hpos : 0 < V := by
    rw [← hvol]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hP).ne'
      hcomp.measure_lt_top.ne
  refine ⟨hpos, hvol, fun j => ?_, fun j k => ?_⟩
  · rw [integral_triang hT _ (continuous_apply j)]
    simp only [simplex_moment1, ← Finset.sum_div]
    rw [div_div]; ring
  · rw [integral_triang hT (fun x => x j * x k) (by fun_prop)]
    simp only [simplex_moment2, ← Finset.sum_div]
    rw [div_div]; ring

def Rp {d : ℕ} (e : Equiv.Perm (Fin d)) : Set (Point d) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, e i < e j → x i < x j}

lemma cube_closed (d : ℕ) : IsClosed {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

lemma Rp_meas {d : ℕ} (e : Equiv.Perm (Fin d)) : MeasurableSet (Rp e) := by
  have h2 : IsOpen {x : Point d | ∀ i j, e i < e j → x i < x j} := by
    have : {x : Point d | ∀ i j, e i < e j → x i < x j} =
        ⋂ i, ⋂ j, {x : Point d | e i < e j → x i < x j} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : e i < e j
    · have : {x : Point d | e i < e j → x i < x j} = {x | x i < x j} := by ext x; simp [h]
      rw [this]
      exact isOpen_lt (continuous_apply (A := fun _ : Fin d => ℝ) i) (continuous_apply (A := fun _ : Fin d => ℝ) j)
    · have : {x : Point d | e i < e j → x i < x j} = univ := by ext x; simp [h]
      rw [this]; exact isOpen_univ
  exact (cube_closed d).measurableSet.inter h2.measurableSet

lemma Rp_disj {d : ℕ} {e e' : Equiv.Perm (Fin d)} (h : e ≠ e') : Disjoint (Rp e) (Rp e') := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hx⟩ ⟨_, hx'⟩
  apply h
  have hm : StrictMono (e' ∘ e.symm) := by
    intro a b hab
    have h1 := hx (e.symm a) (e.symm b) (by simpa using hab)
    simp only [Function.comp]
    rcases lt_trichotomy (e' (e.symm a)) (e' (e.symm b)) with h2 | h2 | h2
    · exact h2
    · have := e'.injective h2; simp at this; exact absurd this hab.ne
    · exact absurd (hx' _ _ h2) (not_lt.2 h1.le)
  have := hm.eq_id
  ext i
  have := congrFun this (e i)
  simp at this
  rw [this]

lemma Rp_preimage {d : ℕ} (e : Equiv.Perm (Fin d)) :
    Rp e = (fun x : Point d => x ∘ e.symm) ⁻¹' Rp 1 := by
  ext x
  simp only [Rp, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp, Equiv.Perm.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 _, fun a b hab => h2 _ _ (by simpa using hab)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by simpa using h1 (e i), fun i j hij => ?_⟩
    simpa using h2 (e i) (e j) hij

lemma Rp_vol {d : ℕ} (e : Equiv.Perm (Fin d)) : volume (Rp e) = volume (Rp (1 : Equiv.Perm (Fin d))) := by
  have hmp := volume_preserving_arrowCongr' (β₁ := ℝ) (β₂ := ℝ) e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  have : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ) : Point d → Point d) =
      fun x => x ∘ e.symm := by
    ext x i; rfl
  rw [Rp_preimage, ← this]
  exact hmp.measure_preimage (Rp_meas 1).nullMeasurableSet

lemma hyper_null {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    volume {x : Point d | x i = x j} = 0 := by
  classical
  let f : Point d →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  have : {x : Point d | x i = x j} = (LinearMap.ker f : Set (Point d)) := by
    ext x; simp [f, sub_eq_zero]
  rw [this]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single i (1:ℝ) : Point d) ∈ LinearMap.ker f := by rw [htop]; trivial
  simp [f, hij, Pi.single_apply] at this

lemma mem_Rp_of_inj {d : ℕ} {x : Point d} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hinj : Function.Injective x) : ∃ e, x ∈ Rp e := by
  refine ⟨(Tuple.sort x).symm, hx, fun i j hij => ?_⟩
  have hsm : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
  have := hsm hij
  simpa using this

lemma nonunion_null (d : ℕ) :
    volume ({x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} \ ⋃ e, Rp e) = 0 := by
  apply measure_mono_null (t := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Point d | x i = x j})
  · rintro x ⟨hx, hnot⟩
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    apply hnot
    obtain ⟨e, he⟩ := mem_Rp_of_inj hx (fun i j hij => by
      by_contra hne; exact hcon i j hne hij)
    exact Set.mem_iUnion.2 ⟨e, he⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => hyper_null hij

lemma volume_cube (d : ℕ) : volume {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} = 1 := by
  have : {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} = Icc 0 1 := by
    ext x; simp [Pi.le_def, forall_and]
  rw [this, Real.volume_Icc_pi]; simp

lemma union_Rp_vol (d : ℕ) (S : Finset (Equiv.Perm (Fin d))) :
    volume (⋃ e ∈ S, Rp e) = S.card * volume (Rp (1 : Equiv.Perm (Fin d))) := by
  rw [measure_biUnion_finset (fun e _ e' _ h => Rp_disj h) (fun e _ => Rp_meas e)]
  simp [Rp_vol]

lemma Rp1_vol (d : ℕ) : (d.factorial : ENNReal) * volume (Rp (1 : Equiv.Perm (Fin d))) = 1 := by
  have hsub : (⋃ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), Rp e) ⊆
      {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
    intro x hx; simp only [Set.mem_iUnion] at hx; obtain ⟨e, _, he⟩ := hx; exact he.1
  have h1 := union_Rp_vol d Finset.univ
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [← h1, ← volume_cube d]
  apply le_antisymm (measure_mono hsub)
  calc volume {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
      ≤ volume ((⋃ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), Rp e) ∪
          ({x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} \ ⋃ e, Rp e)) := by
        apply measure_mono; intro x hx
        by_cases h : x ∈ ⋃ e, Rp e
        · left; simpa using h
        · right; exact ⟨hx, h⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [nonunion_null, add_zero]

lemma part2 (d : ℕ) (r : Fin d → Fin d → Prop) :
    (volume (orderRegion r)).toReal * (d.factorial : ℝ) = (linearExtensions r : ℝ) := by
  classical
  set LE := (Finset.univ.filter fun e : Equiv.Perm (Fin d) => ∀ i j, r i j → e i ≤ e j)
  have hLE : linearExtensions r = LE.card := by
    simp only [linearExtensions, LE]
  have hO : volume (orderRegion r) = volume (⋃ e ∈ LE, Rp e) := by
    have hdiff : volume (orderRegion r \ ⋃ e, Rp e) = 0 :=
      measure_mono_null (fun x (hx : x ∈ orderRegion r \ ⋃ e, Rp e) =>
        (⟨hx.1.1, hx.2⟩ : x ∈ {x : Point d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} \ ⋃ e, Rp e)) (nonunion_null d)
    rw [← measure_inter_conull' hdiff]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, LE, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · rintro ⟨hx, e, he⟩
      refine ⟨e, fun i j hij => ?_, he⟩
      by_contra hlt; have hlt := not_le.1 hlt
      exact absurd (hx.2 i j hij) (not_le.2 (he.2 j i hlt))
    · rintro ⟨e, hle, he⟩
      refine ⟨⟨he.1, fun i j hij => ?_⟩, e, he⟩
      rcases (hle i j hij).lt_or_eq with h | h
      · exact (he.2 i j h).le
      · rw [e.injective h]
  rw [hO, union_Rp_vol, hLE, ENNReal.toReal_mul, mul_assoc]
  have h := congrArg ENNReal.toReal (Rp1_vol d)
  rw [ENNReal.toReal_mul] at h
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at h
  rw [mul_comm (volume _).toReal, h]; simp

def Nv {d : ℕ} (v : Vertices d) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun i j => (Fin.cons (1:ℝ) (v i) : Fin (d+1) → ℝ) j

lemma det_Nv {d : ℕ} (v : Vertices d) : (Nv v).det = (Mv v).det := by
  let N' : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    Matrix.of fun i j => if i = 0 then Nv v 0 j else Nv v i j - Nv v 0 j
  have h1 : (Nv v).det = N'.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0 (by simp)
    intro i j
    by_cases hi : i = 0 <;> simp [N', hi]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h2 : ∀ i : Fin d, N' i.succ 0 = 0 := by intro i; simp [N', Nv]
  simp only [h2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h3 : N' 0 0 = 1 := by simp [N', Nv]
  rw [h3]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1

lemma simplexVolume_eq {d : ℕ} (v : Vertices d) :
    simplexVolume v = |(Nv v).det| / (d.factorial : ℝ) := by
  rw [det_Nv]; rfl

lemma simplexVolume_update {d : ℕ} (v : Vertices d) {p q : Fin (d+1)} (hpq : p ≠ q)
    {α β : ℝ} (hab : α + β = 1) (hβ : 0 ≤ β) :
    simplexVolume (Function.update v q (α • v p + β • v q)) = β * simplexVolume v := by
  classical
  have hN : Nv (Function.update v q (α • v p + β • v q)) =
      (Nv v).updateRow q (α • Nv v p + β • Nv v q) := by
    ext i j
    by_cases hi : i = q
    · subst hi
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Nv, Matrix.updateRow_apply, hab]
      · simp [Nv, Matrix.updateRow_apply]
    · simp [Nv, Matrix.updateRow_apply, hi]
  rw [simplexVolume_eq, simplexVolume_eq, hN, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have h0 : ((Nv v).updateRow q (Nv v p)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hpq
    ext j; simp [Matrix.updateRow_apply, hpq]
  rw [h0, mul_zero, zero_add, abs_mul, abs_of_nonneg hβ, mul_div_assoc]

lemma mem_simplex_iff {d : ℕ} (v : Vertices d) (x : Point d) :
    x ∈ simplex v ↔ ∃ w : Fin (d+1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ j, x j = ∑ i, w i * v i j := by
  rw [simplex_eq_std]
  constructor
  · rintro ⟨w, ⟨h0, h1⟩, rfl⟩
    exact ⟨w, h0, h1, fun j => by simp [Finset.sum_apply]⟩
  · rintro ⟨w, h0, h1, hx⟩
    exact ⟨w, ⟨h0, h1⟩, by ext j; simp [Finset.sum_apply, hx j]⟩

lemma sum3 {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (f : Fin n → ℝ) :
    ∑ i, f i = f p + f q + ∑ i ∈ (Finset.univ.erase p).erase q, f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩)]
  ring

lemma split_cover_aux {d : ℕ} (v : Vertices d) {p q : Fin (d+1)} (hpq : p ≠ q)
    {α β : ℝ} (hab : α + β = 1) (hα : 0 ≤ α) (hβ : 0 < β) (x : Point d)
    (w : Fin (d+1) → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hx : ∀ j, x j = ∑ i, w i * v i j) (hle : α * w q ≤ β * w p) :
    x ∈ simplex (Function.update v q (α • v p + β • v q)) := by
  classical
  rw [mem_simplex_iff]
  set w' : Fin (d+1) → ℝ := fun i => if i = q then w q / β else if i = p then w p - α * w q / β else w i
  have hw'q : w' q = w q / β := by simp [w']
  have hw'p : w' p = w p - α * w q / β := by simp [w', hpq]
  have hT : ∀ i ∈ (Finset.univ.erase p).erase q, w' i = w i ∧
      Function.update v q (α • v p + β • v q) i = v i := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact ⟨by simp [w', hi.1, hi.2.1], by simp [hi.1]⟩
  refine ⟨w', fun i => ?_, ?_, fun j => ?_⟩
  · by_cases hiq : i = q
    · subst hiq; rw [hw'q]; exact div_nonneg (h0 _) hβ.le
    · by_cases hip : i = p
      · subst hip; rw [hw'p]
        have : α * w q / β ≤ w i := by rw [div_le_iff₀ hβ]; linarith
        linarith
      · simp [w', hiq, hip, h0 i]
  · rw [sum3 hpq, hw'p, hw'q, Finset.sum_congr rfl (fun i hi => (hT i hi).1)]
    rw [sum3 hpq] at h1
    field_simp
    have : α = 1 - β := by linarith
    subst this; linear_combination β * h1
  · have e1 := sum3 hpq (fun i => w i * v i j)
    have e2 := sum3 hpq (fun i => w' i * Function.update v q (α • v p + β • v q) i j)
    have e3 : ∑ i ∈ (Finset.univ.erase p).erase q,
        w' i * Function.update v q (α • v p + β • v q) i j =
        ∑ i ∈ (Finset.univ.erase p).erase q, w i * v i j :=
      Finset.sum_congr rfl (fun i hi => by rw [(hT i hi).1, (hT i hi).2])
    rw [hx j, e1, e2, e3, hw'p, hw'q]
    simp only [Function.update_self, Function.update_of_ne hpq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring

lemma simplex_convex {d : ℕ} (v : Vertices d) : Convex ℝ (simplex v) := convex_convexHull ℝ _

lemma vertex_mem {d : ℕ} (v : Vertices d) (i : Fin (d+1)) : v i ∈ simplex v :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

lemma split_cover {d : ℕ} (v : Vertices d) {p q : Fin (d+1)} (hpq : p ≠ q)
    {α β : ℝ} (hab : α + β = 1) (hα : 0 < α) (hβ : 0 < β) :
    simplex v = simplex (Function.update v q (α • v p + β • v q)) ∪
      simplex (Function.update v p (α • v p + β • v q)) := by
  have hq' : α • v p + β • v q ∈ simplex v :=
    simplex_convex v (vertex_mem v p) (vertex_mem v q) hα.le hβ.le hab
  have hsub : ∀ r : Fin (d+1), simplex (Function.update v r (α • v p + β • v q)) ⊆ simplex v := by
    intro r
    apply convexHull_min _ (simplex_convex v)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = r
    · subst hi; simpa using hq'
    · rw [Function.update_of_ne hi]; exact vertex_mem v i
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, h0, h1, hxw⟩ := (mem_simplex_iff v x).1 hx
    by_cases hle : α * w q ≤ β * w p
    · left; exact split_cover_aux v hpq hab hα.le hβ x w h0 h1 hxw hle
    · right
      have := split_cover_aux v hpq.symm (α := β) (β := α) (by linarith) hβ.le hα x w h0 h1 hxw
        (by linarith)
      rwa [add_comm (β • v q)] at this
  · exact Set.union_subset (hsub q) (hsub p)

lemma split_null {d : ℕ} (v : Vertices d) {p q : Fin (d+1)} (hpq : p ≠ q)
    {α β : ℝ} (hab : α + β = 1) (hα : 0 < α) (hβ : 0 < β) :
    volume (simplex (Function.update v q (α • v p + β • v q)) ∩
      simplex (Function.update v p (α • v p + β • v q))) = 0 := by
  have h := measure_union_add_inter (μ := volume) (simplex (Function.update v q (α • v p + β • v q)))
    (simplex_compact (Function.update v p (α • v p + β • v q))).isClosed.measurableSet
  rw [← split_cover v hpq hab hα hβ, volume_simplex, volume_simplex, volume_simplex,
    simplexVolume_update v hpq hab hβ.le] at h
  have h2 : simplexVolume (Function.update v p (α • v p + β • v q)) = α * simplexVolume v := by
    rw [add_comm (α • v p)]; exact simplexVolume_update v hpq.symm (by linarith) hα.le
  have hsv : 0 ≤ simplexVolume v := div_nonneg (abs_nonneg _) (by positivity)
  rw [h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_comm β, hab,
    one_mul] at h
  have := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
  exact this

def phi {d : ℕ} (c : Point d) (x : Point d) : ℝ := ∑ j, c j * x j

def Hs {d : ℕ} (c : Point d) (k : ℝ) : Set (Point d) := {x | phi c x ≤ k}

lemma phi_combo {d : ℕ} (c x y : Point d) (a b : ℝ) :
    phi c (a • x + b • y) = a * phi c x + b * phi c y := by
  simp only [phi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma phi_bary {d : ℕ} (c : Point d) (v : Vertices d) (w : Fin (d+1) → ℝ) (x : Point d)
    (hx : ∀ j, x j = ∑ i, w i * v i j) : phi c x = ∑ i, w i * phi c (v i) := by
  simp only [phi, hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Hs_convex {d : ℕ} (c : Point d) (k : ℝ) : Convex ℝ (Hs c k) := by
  intro x hx y hy a b ha hb hab
  simp only [Hs, Set.mem_ofPred_eq, phi_combo] at *
  have hk : a * k + b * k = k := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

def Tri {d : ℕ} (P : Set (Point d)) : Prop :=
  ∃ S : Finset (Vertices d), P = (⋃ v ∈ S, simplex v) ∧
    ∀ v ∈ S, ∀ w ∈ S, v ≠ w → volume (simplex v ∩ simplex w) = 0

lemma Tri_simplex {d : ℕ} (v : Vertices d) : Tri (simplex v) :=
  ⟨{v}, by simp, by simp⟩

lemma Tri_sub {d : ℕ} {P : Set (Point d)} {S : Finset (Vertices d)}
    (h : P = ⋃ v ∈ S, simplex v) {a : Vertices d} (ha : a ∈ S) : simplex a ⊆ P := by
  rw [h]; exact Set.subset_biUnion_of_mem (u := fun v => simplex v) ha

lemma cut_aux {d : ℕ} (c : Point d) (k : ℝ) : ∀ N : ℕ, ∀ v : Vertices d,
    (Finset.univ.filter fun i => phi c (v i) < k).card *
      (Finset.univ.filter fun i => k < phi c (v i)).card = N →
    Tri (simplex v ∩ Hs c k) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hN
  by_cases hout : ∀ i, phi c (v i) ≤ k
  · have : simplex v ⊆ Hs c k := by
      apply convexHull_min _ (Hs_convex c k)
      rintro _ ⟨i, rfl⟩; exact hout i
    rw [Set.inter_eq_left.2 this]; exact Tri_simplex v
  push Not at hout
  obtain ⟨q, hq⟩ := hout
  by_cases hin : ∀ i, k ≤ phi c (v i)
  · -- all vertices on the far side
    have key : ∀ x ∈ simplex v ∩ Hs c k, ∃ w : Fin (d+1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ j, x j = ∑ i, w i * v i j) ∧ ∀ i, w i ≠ 0 → phi c (v i) = k := by
      rintro x ⟨hx, hxH⟩
      obtain ⟨w, h0, h1, hxw⟩ := (mem_simplex_iff v x).1 hx
      refine ⟨w, h0, h1, hxw, fun i hi => ?_⟩
      have hphi := phi_bary c v w x hxw
      simp only [Hs, Set.mem_ofPred_eq] at hxH
      have hsum : ∑ i, w i * (phi c (v i) - k) ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]; linarith
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * (phi c (v i) - k) :=
        fun i _ => mul_nonneg (h0 i) (by linarith [hin i])
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum
        (Finset.sum_nonneg hnn)) i (Finset.mem_univ i)
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h hi
      · linarith
    by_cases hon : ∃ i0, phi c (v i0) = k
    · obtain ⟨i0, hi0⟩ := hon
      let v' : Vertices d := fun i => if phi c (v i) = k then v i else v i0
      have hv'H : ∀ i, phi c (v' i) = k := by
        intro i; by_cases h : phi c (v i) = k <;> simp [v', h, hi0]
      have hv'S : ∀ i, v' i ∈ simplex v := by
        intro i; by_cases h : phi c (v i) = k <;> simp [v', h, vertex_mem]
      refine ⟨{v'}, ?_, by simp⟩
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨w, h0, h1, hxw, hon⟩ := key x hx
        rw [mem_simplex_iff]
        refine ⟨w, h0, h1, fun j => ?_⟩
        rw [hxw j]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hw : w i = 0
        · simp [hw]
        · simp [v', hon i hw]
      · apply convexHull_min _ ((simplex_convex v).inter (Hs_convex c k))
        rintro _ ⟨i, rfl⟩
        exact ⟨hv'S i, le_of_eq (hv'H i)⟩
    · push Not at hon
      refine ⟨∅, ?_, by simp⟩
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨w, _, h1, _, hw⟩ := key x hx
      have : ∀ i, w i = 0 := fun i => by by_contra h; exact hon i (hw i h)
      simp [this] at h1
  push Not at hin
  obtain ⟨p, hp⟩ := hin
  have hpq : p ≠ q := by intro h; subst h; linarith
  set D := phi c (v q) - phi c (v p) with hD
  have hDpos : 0 < D := by linarith
  set α := (phi c (v q) - k) / D
  set β := (k - phi c (v p)) / D
  have hα : 0 < α := div_pos (by linarith) hDpos
  have hβ : 0 < β := div_pos (by linarith) hDpos
  have hab : α + β = 1 := by
    simp only [α, β]; field_simp; ring
  set q' := α • v p + β • v q
  have hq' : phi c q' = k := by
    simp only [q', phi_combo, α, β]; field_simp; ring
  set vu := Function.update v q q'
  set vw := Function.update v p q'
  -- counting
  have cnt : ∀ (r : Fin (d+1)),
      (Finset.univ.filter fun i => phi c (Function.update v r q' i) < k) ⊆
        (Finset.univ.filter fun i => phi c (v i) < k).erase r ∧
      (Finset.univ.filter fun i => k < phi c (Function.update v r q' i)) ⊆
        (Finset.univ.filter fun i => k < phi c (v i)).erase r := by
    intro r
    constructor <;>
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
      by_cases hir : i = r
      · subst hir; simp [hq'] at hi
      · rw [Function.update_of_ne hir] at hi; exact ⟨hir, hi⟩
  set I := (Finset.univ.filter fun i => phi c (v i) < k)
  set O := (Finset.univ.filter fun i => k < phi c (v i))
  have hpI : p ∈ I := by simp [I, hp]
  have hqO : q ∈ O := by simp [O, hq]
  have hIpos : 0 < I.card := Finset.card_pos.2 ⟨p, hpI⟩
  have hOpos : 0 < O.card := Finset.card_pos.2 ⟨q, hqO⟩
  obtain ⟨cu1, cu2⟩ := cnt q
  obtain ⟨cw1, cw2⟩ := cnt p
  have hu1 : (Finset.univ.filter fun i => phi c (vu i) < k).card ≤ I.card :=
    (Finset.card_le_card cu1).trans (Finset.card_erase_le)
  have hu2 : (Finset.univ.filter fun i => k < phi c (vu i)).card < O.card :=
    lt_of_le_of_lt (Finset.card_le_card cu2) (Finset.card_erase_lt_of_mem hqO)
  have hw1 : (Finset.univ.filter fun i => phi c (vw i) < k).card < I.card :=
    lt_of_le_of_lt (Finset.card_le_card cw1) (Finset.card_erase_lt_of_mem hpI)
  have hw2 : (Finset.univ.filter fun i => k < phi c (vw i)).card ≤ O.card :=
    (Finset.card_le_card cw2).trans (Finset.card_erase_le)
  obtain ⟨Su, hSu, hSu'⟩ := ih _ (by rw [← hN]; nlinarith) vu rfl
  obtain ⟨Sw, hSw, hSw'⟩ := ih _ (by rw [← hN]; nlinarith) vw rfl
  have hcov := split_cover v hpq hab hα hβ
  have hnull := split_null v hpq hab hα hβ
  refine ⟨Su ∪ Sw, ?_, ?_⟩
  · rw [Finset.set_biUnion_union, ← hSu, ← hSw, hcov, Set.union_inter_distrib_right]
  · have subu : ∀ a ∈ Su, simplex a ⊆ simplex vu := fun a ha =>
      (Tri_sub hSu ha).trans Set.inter_subset_left
    have subw : ∀ a ∈ Sw, simplex a ⊆ simplex vw := fun a ha =>
      (Tri_sub hSw ha).trans Set.inter_subset_left
    intro a ha b hb hab'
    rw [Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hSu' a ha b hb hab'
    · exact measure_mono_null (Set.inter_subset_inter (subu a ha) (subw b hb)) hnull
    · exact measure_mono_null (Set.inter_subset_inter (subw a ha) (subu b hb))
        (by rw [Set.inter_comm]; exact hnull)
    · exact hSw' a ha b hb hab'

lemma Tri_inter {d : ℕ} {Q : Set (Point d)} (hQ : Tri Q) (c : Point d) (k : ℝ) :
    Tri (Q ∩ Hs c k) := by
  classical
  obtain ⟨S, hS, hS'⟩ := hQ
  have hcut : ∀ v : Vertices d, Tri (simplex v ∩ Hs c k) := fun v => cut_aux c k _ v rfl
  choose f hf hf' using hcut
  refine ⟨S.biUnion f, ?_, ?_⟩
  · rw [Finset.set_biUnion_biUnion, hS, Set.iUnion₂_inter]
    refine Set.iUnion₂_congr fun v _ => hf v
  · intro a ha b hb hab
    simp only [Finset.mem_biUnion] at ha hb
    obtain ⟨v, hv, ha⟩ := ha
    obtain ⟨w, hw, hb⟩ := hb
    by_cases hvw : v = w
    · subst hvw; exact hf' v a ha b hb hab
    · exact measure_mono_null (Set.inter_subset_inter
        ((Tri_sub (hf v) ha).trans Set.inter_subset_left)
        ((Tri_sub (hf w) hb).trans Set.inter_subset_left)) (hS' v hv w hw hvw)

lemma Tri_iInter {d : ℕ} {ι : Type*} {Q : Set (Point d)} (hQ : Tri Q) (cc : ι → Point d)
    (kk : ι → ℝ) (s : Finset ι) : Tri (Q ∩ ⋂ i ∈ s, Hs (cc i) (kk i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hQ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert, Set.inter_comm (Hs _ _), ← Set.inter_assoc]
    exact Tri_inter ih _ _

lemma Tri_to_fin {d : ℕ} {P : Set (Point d)} (h : Tri P) :
    ∃ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation P v := by
  obtain ⟨S, hS, hS'⟩ := h
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, ?_, ?_⟩
  · rw [hS]; ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hx⟩
      exact ⟨S.equivFin ⟨v, hv⟩, by simpa using hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨_, (S.equivFin.symm i).2, hx⟩
  · intro i j hij
    apply hS' _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2
    intro h
    exact hij (S.equivFin.symm.injective (Subtype.ext h))

noncomputable def bigS {d : ℕ} (a b : Point d) : Vertices d :=
  Fin.cons a (fun l => a + (1 + ∑ j, |b j - a j|) • Pi.single l (1:ℝ))

lemma box_sub {d : ℕ} (a b x : Point d) (hx : ∀ j, a j ≤ x j ∧ x j ≤ b j) :
    x ∈ simplex (bigS a b) := by
  classical
  set L := 1 + ∑ j, |b j - a j| with hL
  have hLpos : 0 < L := by positivity
  set t : Fin d → ℝ := fun l => (x l - a l) / L
  have ht0 : ∀ l, 0 ≤ t l := fun l => div_nonneg (by linarith [(hx l).1]) hLpos.le
  have htsum : ∑ l, t l ≤ 1 := by
    simp only [t, ← Finset.sum_div]
    rw [div_le_one hLpos]
    have : ∀ l ∈ Finset.univ, x l - a l ≤ |b l - a l| := fun l _ =>
      (by linarith [(hx l).2] : x l - a l ≤ b l - a l).trans (le_abs_self _)
    linarith [Finset.sum_le_sum this]
  rw [mem_simplex_iff]
  refine ⟨Fin.cons (1 - ∑ l, t l) t, fun i => ?_, ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp; linarith
    · simpa using ht0 l
  · simp [Fin.sum_univ_succ]
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bigS, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add, Finset.sum_add_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    simp only [t]
    field_simp
    ring

lemma region_eq {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d) :
    region A K a b = ((simplex (bigS a b) ∩ ⋂ j ∈ (Finset.univ : Finset (Fin d)),
      Hs (-(Pi.single j (1:ℝ))) (-a j)) ∩ ⋂ j ∈ (Finset.univ : Finset (Fin d)),
      Hs (Pi.single j (1:ℝ)) (b j)) ∩ ⋂ i ∈ (Finset.univ : Finset (Fin m)), Hs (A i) (K i) := by
  classical
  ext x
  simp only [region, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left, Hs,
    Set.mem_ofPred_eq, phi, Pi.neg_apply, Pi.single_apply, neg_mul, Finset.sum_neg_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', if_true, neg_le_neg_iff]
  constructor
  · rintro ⟨hbox, hA⟩
    exact ⟨⟨⟨box_sub a b x hbox, fun j => (hbox j).1⟩, fun j => (hbox j).2⟩, hA⟩
  · rintro ⟨⟨⟨_, h1⟩, h2⟩, hA⟩
    exact ⟨fun j => ⟨h1 j, h2 j⟩, hA⟩

lemma exists_tri {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d) :
    ∃ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation (region A K a b) v := by
  apply Tri_to_fin
  rw [region_eq]
  exact Tri_iInter (Tri_iInter (Tri_iInter (Tri_simplex _) _ _ _) _ _ _) _ _ _

end OMA.S_mo_233960.Aux

theorem OMA.solution : type_of% @OMA.S_mo_233960.main := by
  refine ⟨fun d m _ _ A K a b hP => ?_, fun d r _ _ _ => OMA.S_mo_233960.Aux.part2 d r⟩
  exact ⟨OMA.S_mo_233960.Aux.exists_tri A K a b,
    fun n v hT => OMA.S_mo_233960.Aux.part1 hP v hT⟩
