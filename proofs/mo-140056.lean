import OMAStatements.S_mo_140056
import Mathlib

-- Credit: @joaonevess, original grid argument and Lean proof in #79373.
-- Source: https://mathoverflow.net/questions/140056
-- Igor Rivin observed the smaller scale of the minimum distance in
-- https://mathoverflow.net/a/140058.

namespace ZetaAux

open MeasureTheory ProbabilityTheory OMA.S_mo_140056 Set

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def box (m : ℕ) (c : Fin 2 → Fin m) : Set E2 :=
  {x | ∀ k, x k ∈ Icc ((c k : ℝ) / m) (((c k : ℝ) + 1) / m)}

lemma box_eq (m : ℕ) (c : Fin 2 → Fin m) :
    box m c = (fun x : E2 => x.ofLp) ⁻¹'
      (Icc (fun k => (c k : ℝ) / m) (fun k => ((c k : ℝ) + 1) / m)) := by
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]

lemma measurableSet_box (m : ℕ) (c : Fin 2 → Fin m) : MeasurableSet (box m c) := by
  rw [box_eq]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma volume_box (m : ℕ) (hm : 0 < m) (c : Fin 2 → Fin m) :
    volume (box m c) = ENNReal.ofReal (1 / m) ^ 2 := by
  rw [box_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : ∀ k, ((c k : ℝ) + 1) / m - (c k : ℝ) / m = 1 / m := by
    intro k; field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma unitSquare_eq : unitSquare = (fun x : E2 => x.ofLp) ⁻¹' Icc 0 1 := by
  ext x
  simp only [unitSquare, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]
  rfl

lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  rw [unitSquare_eq]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

noncomputable def μ0 : Measure E2 := volume.restrict unitSquare

instance : IsProbabilityMeasure μ0 :=
  ⟨by simp [μ0, volume_unitSquare]⟩

lemma cond_eq : ProbabilityTheory.cond volume unitSquare = μ0 := by
  simp [ProbabilityTheory.cond, volume_unitSquare, μ0]

/-- Euclidean distance from coordinate bounds. -/
lemma dist_le_of_coord (x y : E2) (r : ℝ) (hr : 0 ≤ r) (h : ∀ k, dist (x k) (y k) ≤ r) :
    dist x y ≤ Real.sqrt 2 * r := by
  rw [EuclideanSpace.dist_eq]
  have h2 : ∑ k, dist (x k) (y k) ^ 2 ≤ 2 * r ^ 2 := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg (h 0) 2)
      (pow_le_pow_left₀ dist_nonneg (h 1) 2)
  calc Real.sqrt (∑ k, dist (x k) (y k) ^ 2) ≤ Real.sqrt (2 * r ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt 2 * r := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]

lemma dist_le_box {m : ℕ} (c : Fin 2 → Fin m) (x y : E2) (hx : x ∈ box m c)
    (hy : y ∈ box m c) : dist x y ≤ Real.sqrt 2 / m := by
  have := dist_le_of_coord x y (1 / m) (by positivity) (fun k => by
    have h := Real.dist_le_of_mem_Icc (hx k) (hy k)
    have e : ((c k : ℝ) + 1) / m - (c k : ℝ) / m = 1 / m := by ring
    linarith)
  simpa [div_eq_mul_inv] using this

lemma dist_le_square (x y : E2) (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) :
    dist x y ≤ Real.sqrt 2 := by
  have := dist_le_of_coord x y 1 (by norm_num) (fun k => by
    have h := Real.dist_le_of_mem_Icc (hx k) (hy k)
    linarith)
  simpa using this

lemma minDist_le {n : ℕ} (x : Fin n → E2) (i j : Fin n) (hij : i ≠ j) :
    minDist x ≤ dist (x i) (x j) :=
  ciInf_le (Finite.bddBelow_range _) (⟨(i, j), hij⟩ : {p : Fin n × Fin n // p.1 ≠ p.2})

/-- index of a grid cell containing `y ∈ [0,1]` -/
noncomputable def cellIdx (m : ℕ) (hm : 0 < m) (y : ℝ) : Fin m :=
  ⟨min ⌊(m : ℝ) * y⌋₊ (m - 1), by omega⟩

lemma mem_cell (m : ℕ) (hm : 0 < m) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    y ∈ Icc (((cellIdx m hm y : ℕ) : ℝ) / m) ((((cellIdx m hm y : ℕ) : ℝ) + 1) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [cellIdx, mem_Icc, div_le_iff₀ hm', le_div_iff₀ hm',
    Nat.cast_min, Nat.cast_sub (show 1 ≤ m from hm), Nat.cast_one]
  rw [mul_comm y]
  refine ⟨(min_le_left _ _).trans (Nat.floor_le (mul_nonneg hm'.le hy.1)), ?_⟩
  rw [← sub_le_iff_le_add, le_min_iff]
  constructor
  · linarith [Nat.lt_floor_add_one ((m : ℝ) * y)]
  · nlinarith [hy.2]

/-- The event that the points lie in pairwise distinct (closed) cells. -/
def U (n m : ℕ) : Set (Fin n → E2) :=
  ⋃ f : (Fin n ↪ (Fin 2 → Fin m)), Set.univ.pi (fun i => box m (f i))

lemma measurableSet_U (n m : ℕ) : MeasurableSet (U n m) :=
  MeasurableSet.iUnion fun f => MeasurableSet.univ_pi fun i => measurableSet_box m (f i)

lemma pointwise (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (ω : Fin n → E2)
    (hω : ∀ i, ω i ∈ unitSquare) :
    minDist ω ≤ Real.sqrt 2 / m + Real.sqrt 2 * (U n m).indicator 1 ω := by
  by_cases hU : ω ∈ U n m
  · rw [indicator_of_mem hU]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simp only [Pi.one_apply, mul_one]
    refine (minDist_le ω _ _ h01).trans ?_
    exact (dist_le_square _ _ (hω _) (hω _)).trans (le_add_of_nonneg_left (by positivity))
  · rw [indicator_of_notMem hU]
    let g : Fin n → (Fin 2 → Fin m) := fun i k => cellIdx m hm (ω i k)
    have hg : ∀ i, ω i ∈ box m (g i) := fun i k => mem_cell m hm _ (hω i k)
    have hni : ¬ Function.Injective g := fun hinj =>
      hU (mem_iUnion.2 ⟨⟨g, hinj⟩, fun i _ => hg i⟩)
    obtain ⟨i, j, hgij, hij⟩ := Function.not_injective_iff.mp hni
    rw [mul_zero, add_zero]
    exact (minDist_le ω i j hij).trans
      (dist_le_box (g i) _ _ (hg i) (by rw [hgij]; exact hg j))

lemma prob_U (n m : ℕ) (hm : 0 < m) :
    (Measure.pi fun _ : Fin n => μ0) (U n m) ≤
      ((m ^ 2).descFactorial n : ENNReal) * (ENNReal.ofReal (1 / m) ^ 2) ^ n := by
  calc (Measure.pi fun _ : Fin n => μ0) (U n m)
      ≤ ∑ f : (Fin n ↪ (Fin 2 → Fin m)),
          (Measure.pi fun _ : Fin n => μ0) (Set.univ.pi (fun i => box m (f i))) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ f : (Fin n ↪ (Fin 2 → Fin m)), (ENNReal.ofReal (1 / m) ^ 2) ^ n := by
        apply Finset.sum_le_sum
        intro f _
        rw [Measure.pi_pi]
        calc ∏ i, μ0 (box m (f i)) ≤ ∏ _i : Fin n, ENNReal.ofReal (1 / m) ^ 2 := by
              apply Finset.prod_le_prod'
              intro i _
              calc μ0 (box m (f i)) ≤ volume (box m (f i)) := Measure.restrict_apply_le _ _
                _ = _ := volume_box m hm _
          _ = _ := by simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
        simp

/-- For the last h draws, each new point has at most K - h cells left.
Bernoulli's inequality gives a convenient rational bound on the resulting power. -/
lemma ratio_bound (K h : ℕ) (hh : 1 ≤ h) (hK : h ≤ K) :
    (K.descFactorial (2 * h) : ℝ) / (K : ℝ) ^ (2 * h) ≤ (K : ℝ) / (h : ℝ) ^ 2 := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (hh.trans hK)
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hdesc : K.descFactorial (2 * h) ≤ (K - h) ^ h * K ^ h := by
    rw [two_mul, ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right h h),
      Nat.add_sub_cancel]
    exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
  set x : ℝ := (h : ℝ) / K with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hK0]; exact_mod_cast hK
  calc
    _ ≤ (((K : ℝ) - h) ^ h * (K : ℝ) ^ h) / (K : ℝ) ^ (2 * h) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Nat.cast_sub hK]
      exact_mod_cast hdesc
    _ = (1 - x) ^ h := by
      rw [two_mul, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hK0.ne'),
        ← div_pow, sub_div, div_self hK0.ne', hx]
    _ ≤ (K : ℝ) / (h : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← div_le_one hK0, mul_div_assoc, sq, mul_div_assoc]
      change (1 - x) ^ h * (h * x) ≤ 1
      calc
        _ ≤ (1 - x) ^ h * (1 + x) ^ h := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hx1) h)
          linarith [one_add_mul_le_pow (show -2 ≤ x by linarith) h]
        _ = (1 - x ^ 2) ^ h := by rw [← mul_pow]; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

end ZetaAux

open MeasureTheory ProbabilityTheory OMA.S_mo_140056 Set ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140056.main) := by
  rintro ⟨c, hc, H⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (6 / c)
  have ht0 : (0 : ℝ) < t := lt_trans (by positivity) ht
  have ht1 : 0 < t := Nat.cast_pos.mp ht0
  have hct : 6 < c * t := by rw [div_lt_iff₀ hc] at ht; linarith
  -- With these choices the cell diameter and the probability bound are both O(t⁻⁴).
  let h := 2 * t ^ 6
  let n := 2 * h
  let m := 2 * t ^ 4
  have hm0 : 0 < m := by unfold m; positivity
  have hh1 : 1 ≤ h := by show 0 < h; unfold h; positivity
  have hn2 : 2 ≤ n := by unfold n; omega
  have hhK : h ≤ m ^ 2 := by
    unfold h m
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right ht1 (by norm_num))
  let P : Measure (Fin n → E2) := Measure.pi fun _ => μ0
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → E2) => ω i) P :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hunif : ∀ i, pdf.IsUniform (fun ω : Fin n → E2 => ω i) unitSquare P := by
    intro i
    show Measure.map (Function.eval i) P = _
    rw [(measurePreserving_eval (fun _ : Fin n => μ0) i).map_eq, cond_eq]
  have H1 := H n hn2 (Fin n → E2) P inferInstance (fun i ω => ω i) hind hunif
  have hae : ∀ᵐ ω ∂P, ∀ i, ω i ∈ unitSquare :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ0) i).ae
      (ae_restrict_mem (μ := volume) measurableSet_unitSquare : ∀ᵐ x ∂μ0, x ∈ unitSquare)
  have hInd : Integrable (fun ω => Real.sqrt 2 * (U n m).indicator 1 ω) P :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_U n m)).const_mul _
  -- The claimed positive lower bound rules out Lean's default integral value zero.
  have hpos : 0 < c / Real.sqrt n := div_pos hc (Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega)))
  have hI := Integrable.of_integral_ne_zero (hpos.trans_le H1).ne'
  have hGi : Integrable (fun ω => Real.sqrt 2 / m + Real.sqrt 2 * (U n m).indicator 1 ω) P :=
    (integrable_const _).add hInd
  have hbound := integral_mono_ae hI hGi
    (hae.mono fun ω hω => pointwise n m hn2 hm0 ω hω)
  rw [integral_add (integrable_const _) hInd, integral_const, integral_const_mul,
    integral_indicator_one (measurableSet_U n m)] at hbound
  simp only [probReal_univ, one_smul] at hbound
  have hPU : P.real (U n m) ≤ ((m : ℝ) ^ 2) / (h : ℝ) ^ 2 := by
    have hr := ratio_bound (m ^ 2) h hh1 hhK
    rw [Nat.cast_pow] at hr
    refine le_trans ?_ hr
    rw [measureReal_def]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (show 0 ≤ (1 : ℝ) / m by positivity), one_div_pow, mul_one_div]
      using ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (prob_U n m hm0)
  have hsq : Real.sqrt (n : ℝ) = 2 * (t : ℝ) ^ 3 := by
    rw [show (n : ℝ) = (2 * (t : ℝ) ^ 3) ^ 2 by unfold n h; push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have upper := H1.trans (hbound.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPU (Real.sqrt_nonneg _))))
  rw [hsq] at upper
  unfold m h at upper
  push_cast at upper
  apply upper.not_gt
  calc
    _ = 3 * Real.sqrt 2 / (2 * (t : ℝ) ^ 4) := by field_simp; ring
    _ < c * t / (2 * (t : ℝ) ^ 4) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hs : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    _ = c / (2 * (t : ℝ) ^ 3) := by field_simp
