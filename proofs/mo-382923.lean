import OMAStatements.S_mo_382923

open OMA.S_mo_382923
open scoped ContDiff BigOperators
open MeasureTheory Set

namespace OMA.P_mo_382923

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

lemma pd_smooth (i : Fin n) {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

lemma pd_compact (i : Fin n) {f : E n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (pd i f) :=
  hf.fderiv_apply ℝ _

lemma pd_mul (i : Fin n) {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : E n) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  simp [pd, fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

lemma int_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) : Integrable (fun x => f x * g x) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right

lemma parts (i : Fin n) {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) :
    (∫ x, f x * pd i g x) = -(∫ x, pd i f x * g x) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_mul (pd_smooth i hf) hg (pd_compact i hc))
    (int_mul hf (pd_smooth i hg) hc) (int_mul hf hg hc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

variable (b : E n → Fin n → ℝ) (σ : E n → Matrix (Fin n) (Fin n) ℝ)

noncomputable def c (j : Fin n) (x : E n) :=
  b x j - (1 / 2) * ∑ i, pd i (fun y => diffusion σ y i j) x

noncomputable def drift (f h : E n → ℝ) (x : E n) :=
  ∑ j, pd j f x * (c b σ j x * h x)

noncomputable def energy (f h : E n → ℝ) (x : E n) :=
  ∑ k, (∑ j, σ x j k * pd j f x) * (∑ i, σ x i k * pd i h x)

lemma diff_smooth (hs : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => diffusion σ x i j) :=
  ContDiff.sum fun k _ => (hs i k).mul (hs j k)

lemma c_smooth (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i))
    (hs : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) (j : Fin n) :
    ContDiff ℝ ∞ (c b σ j) :=
  (hb j).sub (contDiff_const.mul (ContDiff.sum fun i _ => pd_smooth i (diff_smooth σ hs i j)))

lemma drift_int (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i))
    (hs : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) {f h : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ h) (hc : HasCompactSupport f) :
    Integrable (drift b σ f h) :=
  integrable_finsetSum _ fun j _ =>
    int_mul (pd_smooth j hf) ((c_smooth b σ hb hs j).mul hg) (pd_compact j hc)

lemma energy_expand (f h : E n → ℝ) (x : E n) :
    energy σ f h x = ∑ j, pd j f x * ∑ i, diffusion σ x i j * pd i h x := by
  unfold energy diffusion
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma energy_int (hs : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) {f h : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ h) (hc : HasCompactSupport f) :
    Integrable (energy σ f h) := by
  change Integrable (fun x => energy σ f h x)
  simp_rw [energy_expand]
  exact integrable_finsetSum _ fun j _ => int_mul (pd_smooth j hf)
    (ContDiff.sum fun i _ => (diff_smooth σ hs i j).mul (pd_smooth i hg)) (pd_compact j hc)

set_option maxHeartbeats 1000000 in
lemma form (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i))
    (hs : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) {f h : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ h) (hc : HasCompactSupport f) :
    (∫ x, f x * dualGen b σ h x) =
    (∫ x, drift b σ f h x) - (1 / 2) * (∫ x, energy σ f h x) := by
  have SD (i j : Fin n) : ContDiff ℝ ∞ (fun x => diffusion σ x i j * h x) :=
    (diff_smooth σ hs i j).mul hg
  have SB (i : Fin n) : ContDiff ℝ ∞ (fun x => h x * b x i) := hg.mul (hb i)
  have I (i : Fin n) : Integrable (fun x => f x * pd i (fun y => h y * b y i) x) :=
    int_mul hf (pd_smooth i (SB i)) hc
  have J (i j : Fin n) : Integrable (fun x => f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x) :=
    int_mul hf (pd_smooth j (pd_smooth i (SD i j))) hc
  have U (i : Fin n) : Integrable (fun x => pd i f x * (h x * b x i)) :=
    int_mul (pd_smooth i hf) (SB i) (pd_compact i hc)
  have V (i j : Fin n) : Integrable (fun x => pd j f x * pd i (fun y => diffusion σ y i j * h y) x) :=
    int_mul (pd_smooth j hf) (pd_smooth i (SD i j)) (pd_compact j hc)
  have IU : Integrable (fun x => ∑ i, pd i f x * (h x * b x i)) :=
    integrable_finsetSum _ fun i _ => U i
  have IV : Integrable (fun x => ∑ j, ∑ i, pd j f x * pd i (fun y => diffusion σ y i j * h y) x) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => V i j
  have II : Integrable (fun x => -(∑ i, f x * pd i (fun y => h y * b y i) x)) :=
    (integrable_finsetSum _ fun i _ => I i).neg
  have IJ : Integrable (fun x => ∑ i, ∑ j, f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J i j
  have eq1 : (∫ x, f x * dualGen b σ h x) =
      (∫ x, ∑ i, pd i f x * (h x * b x i)) -
      (1 / 2) * (∫ x, ∑ j, ∑ i, pd j f x * pd i (fun y => diffusion σ y i j * h y) x) := by
    calc
      _ = (∫ x, -(∑ i, f x * pd i (fun y => h y * b y i) x)) +
          (1 / 2) * (∫ x, ∑ i, ∑ j, f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x) := by
        rw [← integral_const_mul, ← integral_add II (IJ.const_mul _)]
        congr 1
        funext x
        simp only [dualGen, Finset.mul_sum, mul_add, mul_neg, ← mul_assoc]
        rw [mul_comm (f x) (1 / 2)]
      _ = _ := by
        have B : (∫ x, -(∑ i, f x * pd i (fun y => h y * b y i) x)) =
            ∫ x, ∑ i, pd i f x * (h x * b x i) := by
          rw [integral_neg, integral_finsetSum _ (fun i _ => I i),
            integral_finsetSum _ (fun i _ => U i)]
          simp_rw [parts _ hf (SB _) hc, Finset.sum_neg_distrib, neg_neg]
        have D (i : Fin n) : (∫ x, ∑ j, f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x) =
            -(∑ j, ∫ x, pd j f x * pd i (fun y => diffusion σ y i j * h y) x) := by
          rw [integral_finsetSum _ (fun j _ => J i j)]
          simp_rw [parts _ hf (pd_smooth i (SD i _)) hc, Finset.sum_neg_distrib]
        have W (j : Fin n) := integral_finsetSum Finset.univ (fun i _ => V i j)
        rw [B, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => J i j),
          integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => V i j)]
        simp_rw [D, W, Finset.sum_neg_distrib]
        rw [Finset.sum_comm (f := fun i j => ∫ x, pd j f x * pd i (fun y => diffusion σ y i j * h y) x)]
        ring
  rw [eq1, ← integral_const_mul, ← integral_sub IU (IV.const_mul _)]
  rw [← integral_const_mul, ← integral_sub (drift_int b σ hb hs hf hg hc)
    ((energy_int σ hs hf hg hc).const_mul _)]
  congr 1
  funext x
  unfold drift c
  rw [energy_expand]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [pd_mul _ (diff_smooth σ hs _ _) hg]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma coord_pd (i j : Fin n) (x : E n) :
    pd j (EuclideanSpace.proj i) x = if i = j then 1 else 0 := by
  unfold pd
  have H : fderiv ℝ (fun y : E n => y i) x = (EuclideanSpace.proj i : E n →L[ℝ] ℝ) :=
    by simpa only [EuclideanSpace.coe_proj] using (ContinuousLinearMap.fderiv (x := x) (EuclideanSpace.proj (𝕜 := ℝ) i))
  change (fderiv ℝ (fun y : E n => y i) x) (EuclideanSpace.single j 1) = _
  rw [H]
  change (EuclideanSpace.single j (1 : ℝ)) i = _
  simp [EuclideanSpace.single_apply]

end OMA.P_mo_382923

open OMA.P_mo_382923

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_382923.main := by
  intro n b σ hb hs
  have symm (i j : Fin n) : (fun y => diffusion σ y i j) = (fun y => diffusion σ y j i) := by
    funext x
    unfold diffusion
    simp only [mul_comm (σ x i _)]
  have balance : (∀ x i, b x i = (1 / 2) * ∑ j, pd j (fun y => diffusion σ y i j) x) ↔
      ∀ j x, c b σ j x = 0 := by
    constructor
    · intro H j x
      unfold c
      rw [H x j]
      simp_rw [symm j]
      ring
    · intro H x j
      have hh := H j x
      unfold c at hh
      simp_rw [symm _ j] at hh
      linarith
  have drift_zero (H : ∀ j x, c b σ j x = 0) (f h : E n → ℝ) : drift b σ f h = 0 := by
    funext x
    simp [drift, H]
  have esymm (f h : E n → ℝ) : energy σ f h = energy σ h f := by
    funext x
    unfold energy
    simp only [mul_comm (∑ j, σ x j _ * pd j f x)]
  constructor
  · rw [balance]
    constructor
    · intro H j x
      have tests (g : E n → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
          (∫ y, c b σ j y * g y ^ 2) = 0 := by
        let q : E n → ℝ := EuclideanSpace.proj j
        have hq : ContDiff ℝ ∞ q := ContinuousLinearMap.contDiff _
        have hqg : ContDiff ℝ ∞ (fun y => q y * g y) := hq.mul hg
        have hqgc : HasCompactSupport (fun y => q y * g y) := hc.mul_left
        have eq := H (fun y => q y * g y) g hqg hqgc hg hc
        rw [form b σ hb hs hqg hg hqgc, form b σ hb hs hg hqg hc, esymm (fun y => q y * g y) g] at eq
        have Z : (∫ y, drift b σ (fun y => q y * g y) g y - drift b σ g (fun y => q y * g y) y) = 0 := by
          rw [integral_sub (drift_int b σ hb hs hqg hg hqgc) (drift_int b σ hb hs hg hqg hc)]
          linarith
        convert Z using 1
        congr 1
        funext y
        symm
        simp only [drift, ← Finset.sum_sub_distrib]
        simp_rw [pd_mul _ hq hg, show ∀ i, pd i q y = if j = i then 1 else 0 from fun i => coord_pd j i y]
        calc
          _ = ∑ i : Fin n, if j = i then c b σ j y * g y ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs with he
            · subst i
              ring
            · ring
          _ = _ := by simp [eq_comm]
      by_contra hn
      let u : Set (E n) := {y | 0 < c b σ j x * c b σ j y}
      have ho : IsOpen u := isOpen_lt continuous_const (continuous_const.mul (c_smooth b σ hb hs j).continuous)
      have hx : x ∈ u := mul_self_pos.mpr hn
      obtain ⟨g, hsub, hgc, hg, _, hgx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
      have hpos : 0 < (∫ y, c b σ j x * (c b σ j y * g y ^ 2)) := by
        apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
          (x := x)
        · exact continuous_const.mul ((c_smooth b σ hb hs j).continuous.mul (hg.continuous.pow 2))
        · have he : (fun y => c b σ j x * (c b σ j y * g y ^ 2)) =
                (fun _ : E n => c b σ j x) * (c b σ j * (g * g)) := by
            funext y
            simp [pow_two]
          rw [he]
          exact ((hgc.mul_right (f' := g)).mul_left (f := c b σ j)).mul_left
        · intro y
          change 0 ≤ c b σ j x * (c b σ j y * g y ^ 2)
          by_cases hy : g y = 0
          · simp [hy]
          · have hp : 0 < c b σ j x * c b σ j y := hsub (subset_tsupport _ hy)
            rw [← mul_assoc]
            exact mul_nonneg hp.le (sq_nonneg _)
        · simp [hgx, hn]
      rw [integral_const_mul, tests g hg hgc, mul_zero] at hpos
      exact (lt_irrefl _ hpos)
    · intro H f h hf hc hg hgc
      rw [form b σ hb hs hf hg hc, form b σ hb hs hg hf hgc,
        drift_zero H, drift_zero H, esymm f h]
  · intro H f hf hc
    rw [form b σ hb hs hf hf hc, drift_zero (balance.mp H)]
    simp only [Pi.zero_apply, integral_zero, zero_sub]
    apply neg_nonpos.mpr
    apply mul_nonneg (by norm_num)
    apply integral_nonneg
    intro x
    unfold energy
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
