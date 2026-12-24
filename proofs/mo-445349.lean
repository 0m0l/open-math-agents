import OMAStatements.S_mo_445349
import Mathlib

open OMA.S_mo_445349 MeasureTheory

private lemma sigma_pos_const {n k : ℕ} (hkn : k ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < sigma k (fun _ : Fin n => a) := by
  apply Finset.sum_pos (fun s _ => Finset.prod_pos fun _ _ => ha)
  exact Finset.powersetCard_nonempty.mpr (by simpa using hkn)

private lemma gamma_const {n k : ℕ} (hkn : k ≤ n) {a : ℝ} (ha : 0 < a) :
    (fun _ : Fin n => a) ∈ gamma n k := by
  let ray : ℝ → Fin n → ℝ := fun t _ => t
  have h := (isPreconnected_Ioi (a := (0 : ℝ))).image ray
    (show Continuous ray from continuous_pi fun _ => continuous_id).continuousOn
  refine h.subset_connectedComponentIn ⟨1, by simp, rfl⟩ ?_ ⟨a, ha, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact sigma_pos_const hkn ht

private lemma solves_const {n k : ℕ} (hkn : k ≤ n) {c : ℝ} (hc : 0 < c) :
    Solves k (fun _ : Sphere n => sigma k (fun _ : Fin n => (1 / 2) / metricScale n c))
      (fun _ => c) := by
  have hs : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, ?_⟩
  intro p
  let _ : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere p),
    fun _ => (1 / 2) / metricScale n c, ?_, gamma_const hkn (by positivity), rfl⟩
  intro i j
  rw [mul_div_cancel₀ _ hs.ne']
  simp [schouten]
  rw [show ‖(0 : Tangent p →L[ℝ] ℝ)‖ = 0 from ContinuousLinearMap.opNorm_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn _ hkn μ
  rintro ⟨G, hG⟩
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : Ambient n)) (r := 1) |>.mpr zero_le_one
  let p : Sphere n := ⟨x, hx⟩
  let a (c : ℝ) := (1 / 2) / metricScale n c
  let K (c : ℝ) := sigma k (fun _ : Fin n => a c)
  have eq (c : ℝ) (hc : 0 < c) : c = (∫ y, G p y ∂μ) * K c := by
    rw [← integral_mul_const]
    exact (hG _ _ (solves_const hkn hc) p).2
  have hs : metricScale n 1 ≤ metricScale n 2 := by
    unfold metricScale
    rw [Real.one_rpow]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    exact Real.one_le_rpow (by norm_num) (div_nonneg (by norm_num) (sub_nonneg.mpr hn'))
  have ha (c : ℝ) (hc : 0 < c) : 0 < a c :=
    div_pos (by norm_num) (Real.rpow_pos_of_pos hc _)
  have hle : a 2 ≤ a 1 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos zero_lt_one _) hs
  have hK : K 2 ≤ K 1 := by
    apply Finset.sum_le_sum
    intro s _
    exact Finset.prod_le_prod (fun _ _ => (ha 2 (by norm_num)).le) (fun _ _ => hle)
  have hI : 0 ≤ ∫ y, G p y ∂μ := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos h (show 0 < K 1 from sigma_pos_const hkn (ha 1 zero_lt_one))
    rw [← eq 1 zero_lt_one] at hneg
    exact not_lt_of_ge zero_le_one hneg
  have h := mul_le_mul_of_nonneg_left hK hI
  rw [← eq 2 (by norm_num), ← eq 1 zero_lt_one] at h
  norm_num at h
