import OMAStatements.S_mo_297667

namespace OMA.P

open MeasureTheory ProbabilityTheory OMA.S_mo_297667
open scoped BigOperators

private noncomputable def binOf (T : ℕ) (x : ℝ) : Bin T :=
  ⟨max (-((T : ℤ) ^ 2)) (min ((T : ℤ) ^ 2) ⌊(T : ℝ) * x⌋), by
    simp only [Finset.mem_Icc, le_max_iff, max_le_iff, le_min_iff, min_le_iff]
    exact ⟨Or.inl le_rfl, by nlinarith, Or.inl le_rfl⟩⟩

private noncomputable def quant (d M T : ℕ) (A : Mat d M) : Mat d M :=
  fun ij => ((binOf T (A ij)).val : ℝ) / T

private lemma mem_cell_iff {T : ℕ} (hT : 0 < T) (x : ℝ) (j : Bin T) :
    x ∈ cell T j ↔ binOf T x = j := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT2 : (1 : ℤ) ≤ (T : ℤ) ^ 2 := by nlinarith
  have hj := Finset.mem_Icc.mp j.2
  set N : ℤ := (T : ℤ) ^ 2
  set k : ℤ := ⌊(T : ℝ) * x⌋
  have hk1 : (k : ℝ) ≤ (T : ℝ) * x := Int.floor_le _
  have hk2 : (T : ℝ) * x < (k : ℝ) + 1 := Int.lt_floor_add_one _
  unfold cell
  by_cases hlo : j.val = -N
  · rw [if_pos hlo]; simp only [Set.mem_Iio, Subtype.ext_iff, binOf, hlo, lt_div_iff₀ hTp, mul_comm x]
    constructor
    · intro hx; have : k < -N + 1 := Int.floor_lt.mpr (by push_cast at hx ⊢; linarith); omega
    · intro h; have : (k : ℝ) ≤ ((-N : ℤ) : ℝ) := Int.cast_le.mpr (by omega); push_cast at this ⊢; linarith
  · rw [if_neg hlo]
    by_cases hhi : j.val = N
    · rw [if_pos hhi]; simp only [Set.mem_Ici, Subtype.ext_iff, binOf, hhi, div_le_iff₀ hTp, mul_comm x]
      constructor
      · intro hx; have : N ≤ k := Int.le_floor.mpr (by linarith); omega
      · intro h; have : (N : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (by omega); linarith
    · rw [if_neg hhi]; simp only [Set.mem_Ico, Subtype.ext_iff, binOf, div_le_iff₀ hTp, lt_div_iff₀ hTp, mul_comm x]
      constructor
      · rintro ⟨h1, h2⟩; rw [Int.floor_eq_iff.mpr ⟨h1, by linarith⟩]; omega
      · intro h; obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp (show k = j.val by omega); exact ⟨h1, by linarith⟩

private lemma abs_sub_binOf_le {T : ℕ} (hT : 0 < T) (x : ℝ) :
    |x - ((binOf T x).val : ℝ) / T| ≤ (1 + x ^ 2) / T := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hm : x ∈ cell T (binOf T x) := (mem_cell_iff hT x _).mpr rfl
  set j := binOf T x
  unfold cell at hm
  rw [abs_le, le_div_iff₀ hTp, ← neg_div, div_le_iff₀ hTp]
  have hq : ((j.val : ℝ) / T) * T = j.val := div_mul_cancel₀ _ hTp.ne'
  split_ifs at hm with hlo hhi
  · simp only [Set.mem_Iio, lt_div_iff₀ hTp, mul_comm x, hlo, Int.cast_neg, Int.cast_pow, Int.cast_natCast] at hm hq ⊢
    constructor <;> nlinarith [sq_nonneg (x + T)]
  · simp only [Set.mem_Ici, div_le_iff₀ hTp, mul_comm x, hhi, Int.cast_pow, Int.cast_natCast] at hm hq ⊢
    constructor <;> nlinarith [sq_nonneg (x - T)]
  · simp only [Set.mem_Ico, div_le_iff₀ hTp, lt_div_iff₀ hTp, mul_comm x] at hm
    constructor <;> nlinarith [sq_nonneg x]

private lemma norm_col_le {d M : ℕ} (A : Mat d M) (i : Fin M) :
    ‖col A i‖ ≤ ∑ j : Fin d, |A (i, j)| := by
  rw [show col A i = ∑ j : Fin d, A (i, j) • PiLp.single 2 j (1 : ℝ) by ext j; simp [col, Pi.single_apply]]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by simp [norm_smul])

private lemma distHull_le {d M : ℕ} (A : Mat d M) {w : Fin M → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : distHull A ≤ ‖mix A w‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ => hr ▸ norm_nonneg _⟩ ⟨w, h0, h1, rfl⟩

private lemma simplex_ne {d M : ℕ} (hM : 0 < M) (A : Mat d M) :
    {r : ℝ | ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ r = ‖mix A w‖}.Nonempty :=
  ⟨_, fun i => if i = ⟨0, hM⟩ then 1 else 0, fun _ => by dsimp only; split_ifs <;> norm_num, by simp, rfl⟩

private lemma abs_distHull_sub_le {d M : ℕ} (hM : 0 < M) (A B : Mat d M) :
    |distHull A - distHull B| ≤ ∑ ij : Fin M × Fin d, |A ij - B ij| := by
  have one : ∀ X Y : Mat d M, distHull X - distHull Y ≤ ∑ ij, |X ij - Y ij| := fun X Y => by
    suffices distHull X - ∑ ij, |X ij - Y ij| ≤ distHull Y by linarith
    refine le_csInf (simplex_ne hM Y) ?_
    rintro _ ⟨w, hw0, hw1, rfl⟩
    have hX := distHull_le X hw0 hw1
    have hdiff : mix X w - mix Y w = ∑ i : Fin M, w i • col (fun ij => X ij - Y ij) i := by
      simp only [mix, ← Finset.sum_sub_distrib, ← smul_sub]; exact Finset.sum_congr rfl fun _ _ => rfl
    have hn : ‖mix X w‖ - ‖mix Y w‖ ≤ ∑ ij, |X ij - Y ij| := by
      refine (norm_sub_norm_le _ _).trans <| hdiff ▸ (norm_sum_le _ _).trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
      exact (mul_le_mul (by linarith [Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ i)])
        (norm_col_le _ i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  exact abs_le.mpr ⟨by linarith [one B A, Finset.sum_congr rfl fun ij (_ : ij ∈ Finset.univ) => abs_sub_comm (B ij) (A ij)], one A B⟩

private lemma grid_bounds {d M K : ℕ} (hM : 0 < M) (hK : 0 < K) (A : Mat d M)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ i, ‖col A i‖ ≤ R) :
    distHull A ≤ grid K A ∧ grid K A - distHull A ≤ 2 * (M : ℝ) * R / K := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · refine Finset.le_inf' _ _ fun g _ => distHull_le A
      (fun _ => div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) ?_
    unfold weights; rw [← Finset.sum_div]
    exact div_self (ne_of_gt <| lt_of_lt_of_le (show (0 : ℝ) < ((g ⟨0, hM⟩).val + 1 : ℝ) by positivity)
      (Finset.single_le_sum (f := fun j : Fin M => ((g j).val + 1 : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ (⟨0, hM⟩ : Fin M))))
  · suffices grid K A - 2 * (M : ℝ) * R / K ≤ distHull A by linarith
    refine le_csInf (simplex_ne hM A) ?_
    rintro _ ⟨w, hw0, hw1, rfl⟩
    let g : Fin M → Fin (K + 1) := fun i =>
      ⟨Nat.floor ((K : ℝ) * w i), Nat.lt_succ_of_le <| Nat.floor_le_of_le <| by
        nlinarith [Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ i)]⟩
    let r : Fin M → ℝ := fun i => ((g i).val + 1 : ℝ) - (K : ℝ) * w i
    let S : ℝ := ∑ i : Fin M, ((g i).val + 1 : ℝ)
    let Rs : ℝ := ∑ i : Fin M, r i
    have hr0 : ∀ i, 0 < r i := fun i => by dsimp [r, g]; linarith [Nat.lt_floor_add_one ((K : ℝ) * w i)]
    have hRs0 : 0 ≤ Rs := Finset.sum_nonneg fun i _ => (hr0 i).le
    have hRsM : Rs ≤ M := (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => by
      dsimp [r, g]; linarith [Nat.floor_le (mul_nonneg hKp.le (hw0 i))]).trans_eq (by simp)
    have hS : S = K + Rs := by
      have : S - Rs = ∑ i : Fin M, (K : ℝ) * w i := by
        dsimp [S, Rs, r]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← Finset.mul_sum, hw1, mul_one] at this; linarith
    have hSp : 0 < S := by linarith
    have hl1 : ∑ i : Fin M, |weights g i - w i| ≤ 2 * (M : ℝ) / K := by
      have ht : ∀ i, |weights g i - w i| ≤ (r i + Rs * w i) / S := fun i => by
        have heq : weights g i - w i = (r i - Rs * w i) / S := by
          change ((g i).val + 1 : ℝ) / S - w i = _; rw [div_sub' hSp.ne', hS]; dsimp [r]; ring
        rw [heq, abs_div, abs_of_pos hSp]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq <| by rw [abs_of_pos (hr0 i), abs_of_nonneg (mul_nonneg hRs0 (hw0 i))]) hSp.le
      calc ∑ i, |weights g i - w i| ≤ ∑ i, (r i + Rs * w i) / S := Finset.sum_le_sum fun i _ => ht i
        _ = 2 * Rs / S := by rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]; ring
        _ ≤ 2 * (M : ℝ) / K := by rw [div_le_div_iff₀ hSp hKp]; nlinarith
    have hgrid : grid K A ≤ ‖mix A (weights g)‖ :=
      Finset.inf'_le (fun h : Fin M → Fin (K + 1) => ‖mix A (weights h)‖) (Finset.mem_univ g)
    have hmix : ‖mix A (weights g)‖ - ‖mix A w‖ ≤ 2 * (M : ℝ) * R / K := by
      refine (norm_sub_norm_le _ _).trans ?_
      have hs : mix A (weights g) - mix A w = ∑ i, (weights g i - w i) • col A i := by
        simp only [mix, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [hs]
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun i => |weights g i - w i| * R) fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hR i) (abs_nonneg _)).trans ?_
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hl1 hR0, show 2 * (M : ℝ) / K * R = 2 * (M : ℝ) * R / K by ring]
    linarith

private lemma integral_grid_quant {d M T : ℕ} (hT : 0 < T) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun A : Mat d M => grid (T ^ 2) (quant d M T A)) (law d M μ) ∧
      (∫ A : Mat d M, grid (T ^ 2) (quant d M T A) ∂law d M μ) = estimate d M T μ := by
  have : IsProbabilityMeasure (law d M μ) := by unfold law; infer_instance
  let P (b : Fin M × Fin d → Bin T) : Set (Mat d M) := Set.univ.pi fun ij => cell T (b ij)
  let v (b : Fin M × Fin d → Bin T) : ℝ := grid (T ^ 2) (fun ij => ((b ij).val : ℝ) / T)
  have hPm : ∀ b, MeasurableSet (P b) := fun _ => MeasurableSet.univ_pi fun _ => by unfold cell; split_ifs <;> measurability
  have hfun : (fun A => grid (T ^ 2) (quant d M T A)) = fun A => ∑ b, (P b).indicator (fun _ => v b) A := by
    ext A; let bA := fun ij => binOf T (A ij)
    have hm : ∀ b, A ∈ P b ↔ b = bA := fun b => by simp only [P, Set.mem_univ_pi, mem_cell_iff hT, bA, funext_iff, eq_comm]
    rw [Finset.sum_eq_single bA (fun b _ hb => Set.indicator_of_notMem (mt (hm b).mp hb) _)
      (fun h => absurd (Finset.mem_univ bA) h), Set.indicator_of_mem ((hm bA).mpr rfl)]; rfl
  have hint : ∀ b, Integrable ((P b).indicator (fun _ => v b)) (law d M μ) := fun b =>
    (integrable_const (v b)).indicator (hPm b)
  refine ⟨hfun ▸ integrable_finsetSum Finset.univ fun b _ => hint b, ?_⟩
  rw [hfun, integral_finsetSum Finset.univ fun b _ => hint b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_indicator_const _ (hPm b), smul_eq_mul]; congr 1
  simp only [Measure.real, law, P, Measure.pi_pi, ENNReal.toReal_prod]

private lemma main_bound (d M T : ℕ) (hM : 0 < M) (hT : 0 < T)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) (hvar : (∫ x : ℝ, x ^ 2 ∂μ) ≤ 1) :
    |(∫ A, distHull A ∂law d M μ) - estimate d M T μ| ≤ 4 * (d : ℝ) * M / T := by
  have : IsProbabilityMeasure (law d M μ) := by unfold law; infer_instance
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmap (ij) : Measure.map (Function.eval ij) (law d M μ) = μ :=
    (measurePreserving_eval (fun _ : Fin M × Fin d => μ) ij).map_eq
  have hintSq (ij) : Integrable (fun A : Mat d M => (A ij) ^ 2) (law d M μ) :=
    (integrable_map_measure (g := fun x : ℝ => x ^ 2) (by fun_prop) (measurable_pi_apply ij).aemeasurable).mp ((hmap ij).symm ▸ hsq)
  have hvalSq (ij) : (∫ A : Mat d M, (A ij) ^ 2 ∂law d M μ) = ∫ x : ℝ, x ^ 2 ∂μ :=
    (integral_map (measurable_pi_apply ij : Measurable (fun A : Mat d M => A ij)).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm.trans (by rw [hmap ij])
  have hcont : Continuous (distHull (d := d) (M := M)) :=
    (LipschitzWith.of_dist_le_mul (K := Fintype.card (Fin M × Fin d)) fun A B => by
      rw [Real.dist_eq]
      exact (abs_distHull_sub_le hM A B).trans <| (Finset.sum_le_sum fun ij _ => by
        simpa only [Real.dist_eq] using dist_le_pi_dist A B ij).trans_eq (by simp)).continuous
  have hintD : Integrable (distHull (d := d) (M := M)) (law d M μ) := by
    refine (integrable_finsetSum Finset.univ fun ij _ => (integrable_const (1 : ℝ)).add (hintSq ij)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun A => ?_)
    rw [Real.norm_of_nonneg (by unfold distHull; exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ => hr ▸ norm_nonneg _)]
    let i₀ : Fin M := ⟨0, hM⟩
    have h0 : distHull A ≤ ‖col A i₀‖ := (distHull_le A (w := fun i => if i = i₀ then 1 else 0)
      (fun _ => by split_ifs <;> norm_num) (by simp)).trans_eq (by simp [mix])
    refine h0.trans <| (norm_col_le A i₀).trans ?_
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (|A (i₀, j)| - 1), sq_abs (A (i₀, j))]).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (1 + (A (i, j)) ^ 2)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i₀))
  obtain ⟨hintQ, hest⟩ := integral_grid_quant (d := d) (M := M) hT μ
  let rhs (A : Mat d M) : ℝ := (∑ ij, (1 + (A ij) ^ 2) / T) + 2 * (d : ℝ) * M / T
  have hbound : ∀ A, |distHull A - grid (T ^ 2) (quant d M T A)| ≤ rhs A := fun A => by
    have h1 := (abs_distHull_sub_le hM A (quant d M T A)).trans (Finset.sum_le_sum fun ij _ => abs_sub_binOf_le hT (A ij))
    have hR : ∀ i, ‖col (quant d M T A) i‖ ≤ (d : ℝ) * T := fun i =>
      (norm_col_le _ i).trans <| (Finset.sum_le_sum (g := fun _ => (T : ℝ)) fun j _ => by
        dsimp only [quant]; set q := binOf T (A (i, j)); have hj := Finset.mem_Icc.mp q.2
        have : -((T : ℝ) ^ 2) ≤ q.val ∧ (q.val : ℝ) ≤ (T : ℝ) ^ 2 := ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
        rw [abs_le, le_div_iff₀ hTp, div_le_iff₀ hTp]; constructor <;> nlinarith).trans_eq (by simp)
    obtain ⟨hge, hle⟩ := grid_bounds hM (pow_pos hT 2) (quant d M T A) ((d : ℝ) * T) (by positivity) hR
    have h2 : |distHull (quant d M T A) - grid (T ^ 2) (quant d M T A)| ≤ 2 * (d : ℝ) * M / T := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      exact hle.trans_eq (by push_cast; field_simp [hTp.ne'])
    linarith [abs_sub_le (distHull A) (distHull (quant d M T A)) (grid (T ^ 2) (quant d M T A))]
  have hintT (ij) : Integrable (fun A : Mat d M => (1 + (A ij) ^ 2) / T) (law d M μ) :=
    ((integrable_const (1 : ℝ)).add (hintSq ij)).div_const (T : ℝ)
  have hintS : Integrable (fun A : Mat d M => ∑ ij, (1 + (A ij) ^ 2) / T) (law d M μ) :=
    integrable_finsetSum Finset.univ fun ij _ => hintT ij
  rw [← hest, ← integral_sub hintD hintQ]
  calc |∫ A, (distHull A - grid (T ^ 2) (quant d M T A)) ∂law d M μ|
      ≤ ∫ A, |distHull A - grid (T ^ 2) (quant d M T A)| ∂law d M μ := abs_integral_le_integral_abs
    _ ≤ ∫ A, rhs A ∂law d M μ := integral_mono (hintD.sub hintQ).abs (hintS.add (integrable_const _)) hbound
    _ = (∑ ij : Fin M × Fin d, (1 + ∫ x : ℝ, x ^ 2 ∂μ) / T) + 2 * (d : ℝ) * M / T := by
        dsimp only [rhs]
        rw [integral_add hintS (integrable_const _), integral_finsetSum Finset.univ fun ij _ => hintT ij,
          integral_const, probReal_univ, one_smul]
        congr 1; refine Finset.sum_congr rfl fun ij _ => ?_
        rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hintSq ij), integral_const, probReal_univ, one_smul, hvalSq]
    _ ≤ (∑ _ij : Fin M × Fin d, (2 : ℝ) / T) + 2 * (d : ℝ) * M / T :=
        add_le_add (Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right (by linarith) hTp.le) le_rfl
    _ = 4 * (d : ℝ) * M / T := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring

end OMA.P

open MeasureTheory ProbabilityTheory OMA.S_mo_297667

theorem OMA.solution : type_of% @OMA.S_mo_297667.main := by
  have hd (c : ℝ) : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac c) := integrable_dirac (by norm_num)
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine ⟨OMA.P.main_bound, ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩,
    ((hd (-1)).add_measure (hd 1)).smul_measure (by simp),
    by unfold coin; rw [integral_smul_measure, integral_add_measure (hd (-1)) (hd 1), integral_dirac, integral_dirac]; norm_num,
    hmem.integrable_sq, ?_⟩
  have hv := variance_eq_sub hmem
  rw [variance_id_gaussianReal] at hv
  simp only [Pi.pow_apply, id_eq, NNReal.coe_one, integral_id_gaussianReal] at hv
  linarith
