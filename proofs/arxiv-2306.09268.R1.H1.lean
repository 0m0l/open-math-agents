-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2306_09268_R1

namespace OMA.P_arxiv_2306_09268_R1_H1

open MeasureTheory
open scoped BigOperators

private abbrev E (n : ℕ) := Fin n → ℝ

private def dot {n : ℕ} (x y : E n) : ℝ :=
  ∑ i, x i * y i

private def polarAt {n : ℕ} (K : Set (E n)) (x : E n) : Set (E n) :=
  {y | ∀ z ∈ K, dot y (z - x) ≤ 1}

private noncomputable def forwardBall {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) :
    Set (E n) :=
  (fun y : E n => c + (1 - Real.exp (-r)) • (y - c)) '' K

private noncomputable def funkVolume {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) : ℝ :=
  ∫ x in forwardBall K c r, (volume (polarAt K x)).toReal

private def simplex (n : ℕ) : Set (E n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

private noncomputable def barycenter (n : ℕ) : E n :=
  fun _ => 1 / ((n : ℝ) + 1)

private def unitCube (n : ℕ) : Set (E n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)

private def openSimplex (n : ℕ) : Set (E n) :=
  {u | (∀ i, 0 < u i) ∧ (∑ i, u i) ≤ 1}

private def weightedBall {n : ℕ} (p q : E n) : Set (E n) :=
  {y | (∑ i, if 0 ≤ y i then y i * p i else (-y i) * q i) ≤ 1}

/-! ### Section 1: 1D log integral and AM-GM lower bound -/

private lemma one_sub_exp_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) := by
  have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  linarith

private lemma two_mul_exp_sub_one_pos {r : ℝ} (hr : 0 < r) : 0 < 2 * Real.exp r - 1 := by
  have hgt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  linarith

private lemma integral_inv_add_sub {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∫ t in Set.Icc (-((1 - Real.exp (-r)) * a)) ((1 - Real.exp (-r)) * b),
        (1 / (a + t) + 1 / (b - t)) =
      Real.log (((a + (1 - Real.exp (-r)) * b) * (b + (1 - Real.exp (-r)) * a)) /
        (a * b * Real.exp (-r) ^ 2)) := by
  set lam : ℝ := 1 - Real.exp (-r)
  have hlam : 0 < lam := one_sub_exp_neg_pos hr
  have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hle : -(lam * a) ≤ lam * b := by nlinarith
  have hat_pos : ∀ t ∈ Set.Icc (-(lam * a)) (lam * b), 0 < a + t := by
    intro t ht
    have h1 : a - lam * a = a * Real.exp (-r) := by simp only [lam]; ring
    nlinarith [ht.1]
  have hbt_pos : ∀ t ∈ Set.Icc (-(lam * a)) (lam * b), 0 < b - t := by
    intro t ht
    have h1 : b - lam * b = b * Real.exp (-r) := by simp only [lam]; ring
    nlinarith [ht.2]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun t => Real.log (a + t) - Real.log (b - t)
  have hderiv : ∀ t ∈ Set.uIcc (-(lam * a)) (lam * b),
      HasDerivAt F (1 / (a + t) + 1 / (b - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have h1 : HasDerivAt (fun x => Real.log (a + x)) (1 / (a + t)) t := by
      have ha' : HasDerivAt (fun x => a + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add a
      simpa using ha'.log (ne_of_gt (hat_pos t ht))
    have h2 : HasDerivAt (fun x => Real.log (b - x)) (-1 / (b - t)) t := by
      have hb' : HasDerivAt (fun x => b - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub b
      simpa using hb'.log (ne_of_gt (hbt_pos t ht))
    have hsub := h1.sub h2
    have heq : 1 / (a + t) - -1 / (b - t) = 1 / (a + t) + 1 / (b - t) := by ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun t => 1 / (a + t) + 1 / (b - t)) volume
      (-(lam * a)) (lam * b) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t ht => ne_of_gt (hat_pos t ht))
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => ne_of_gt (hbt_pos t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h1 : a + -(lam * a) = a * Real.exp (-r) := by simp only [lam]; ring
  have h2 : b - lam * b = b * Real.exp (-r) := by simp only [lam]; ring
  have h3 : b - -(lam * a) = b + lam * a := by ring
  rw [h1, h2, h3]
  have hp1 : 0 < a + lam * b := by positivity
  have hp2 : 0 < b + lam * a := by positivity
  have hp3 : 0 < a * Real.exp (-r) := by positivity
  have hp4 : 0 < b * Real.exp (-r) := by positivity
  have hsplit :
      Real.log (a + lam * b) - Real.log (b * Real.exp (-r)) -
          (Real.log (a * Real.exp (-r)) - Real.log (b + lam * a)) =
        (Real.log (a + lam * b) + Real.log (b + lam * a)) -
          (Real.log (a * Real.exp (-r)) + Real.log (b * Real.exp (-r))) := by
    ring
  rw [hsplit, ← Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2),
    ← Real.log_mul (ne_of_gt hp3) (ne_of_gt hp4),
    ← Real.log_div (ne_of_gt (mul_pos hp1 hp2)) (ne_of_gt (mul_pos hp3 hp4))]
  congr 2
  ring

private lemma log_ratio_ge {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    2 * Real.log (2 * Real.exp r - 1) ≤
      Real.log (((a + (1 - Real.exp (-r)) * b) * (b + (1 - Real.exp (-r)) * a)) /
        (a * b * Real.exp (-r) ^ 2)) := by
  set lam : ℝ := 1 - Real.exp (-r)
  have hlam : 0 < lam := one_sub_exp_neg_pos hr
  have hpos : 0 < 2 * Real.exp r - 1 := two_mul_exp_sub_one_pos hr
  have hexp_mul : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow : 2 * Real.log (2 * Real.exp r - 1) = Real.log ((2 * Real.exp r - 1) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow]
  apply Real.log_le_log (pow_pos hpos 2)
  have hden : 0 < a * b * Real.exp (-r) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hlhs : (2 * Real.exp r - 1) ^ 2 * (a * b * Real.exp (-r) ^ 2) =
      (1 + lam) ^ 2 * (a * b) := by
    have hkey : (2 * Real.exp r - 1) * Real.exp (-r) = 1 + lam := by
      simp only [lam]
      calc (2 * Real.exp r - 1) * Real.exp (-r)
          = 2 * (Real.exp r * Real.exp (-r)) - Real.exp (-r) := by ring
        _ = 2 * 1 - Real.exp (-r) := by rw [hexp_mul]
        _ = 1 + (1 - Real.exp (-r)) := by ring
    calc (2 * Real.exp r - 1) ^ 2 * (a * b * Real.exp (-r) ^ 2)
        = ((2 * Real.exp r - 1) * Real.exp (-r)) ^ 2 * (a * b) := by ring
      _ = (1 + lam) ^ 2 * (a * b) := by rw [hkey]
  rw [hlhs]
  have hdiff : (a + lam * b) * (b + lam * a) - (1 + lam) ^ 2 * (a * b) =
      lam * (a - b) ^ 2 := by ring
  nlinarith [sq_nonneg (a - b)]

private lemma log_ratio_eq_of_eq {a r : ℝ} (ha : 0 < a) :
    Real.log (((a + (1 - Real.exp (-r)) * a) * (a + (1 - Real.exp (-r)) * a)) /
        (a * a * Real.exp (-r) ^ 2)) =
      2 * Real.log (2 * Real.exp r - 1) := by
  have hexp_mul : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : a * a * Real.exp (-r) ^ 2 ≠ 0 := by positivity
  have hfrac : ((a + (1 - Real.exp (-r)) * a) * (a + (1 - Real.exp (-r)) * a)) /
      (a * a * Real.exp (-r) ^ 2) = (2 * Real.exp r - 1) ^ 2 := by
    rw [div_eq_iff hden]
    have hkey : (2 * Real.exp r - 1) * Real.exp (-r) = 2 - Real.exp (-r) := by
      calc (2 * Real.exp r - 1) * Real.exp (-r)
          = 2 * (Real.exp r * Real.exp (-r)) - Real.exp (-r) := by ring
        _ = 2 * 1 - Real.exp (-r) := by rw [hexp_mul]
        _ = 2 - Real.exp (-r) := by ring
    calc (a + (1 - Real.exp (-r)) * a) * (a + (1 - Real.exp (-r)) * a)
        = (2 - Real.exp (-r)) ^ 2 * (a * a) := by ring
      _ = ((2 * Real.exp r - 1) * Real.exp (-r)) ^ 2 * (a * a) := by rw [hkey]
      _ = (2 * Real.exp r - 1) ^ 2 * (a * a * Real.exp (-r) ^ 2) := by ring
  rw [hfrac, Real.log_pow]
  norm_num

/-! ### Section 2: Translation invariance and complete dimension-1 proof -/

private lemma funkVolume_translate {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) :
    funkVolume K c r = funkVolume ((fun y => y - c) '' K) 0 r := by
  unfold funkVolume
  have hfb : forwardBall K c r =
      (· + c) '' forwardBall ((fun y => y - c) '' K) 0 r := by
    ext x
    simp only [forwardBall, Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨0 + (1 - Real.exp (-r)) • ((y - c) - 0), ⟨y - c, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      simp [add_comm]
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simp [add_comm]
  have hpol : ∀ u : E n, polarAt K (u + c) = polarAt ((fun y => y - c) '' K) u := by
    intro u
    ext y
    simp only [polarAt, Set.mem_ofPred_eq, Set.forall_mem_image]
    refine forall₂_congr fun z _ => ?_
    have hsub : z - (u + c) = (z - c) - u := by abel
    rw [hsub]
  rw [hfb, (measurePreserving_add_right volume c).setIntegral_image_emb
    (measurableEmbedding_addRight c)]
  congr 1
  ext u
  rw [hpol u]

private lemma compact_convex_fin1_eq_Icc (K : Set (E 1)) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (0 : E 1) ∈ interior K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ K = {x : E 1 | x 0 ∈ Set.Icc (-a) b} := by
  let e : E 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let S : Set ℝ := e '' K
  have hS_comp : IsCompact S := hcomp.image e.continuous
  have hS_conv : Convex ℝ S := hconv.linear_image e.toLinearMap
  have hS_int : (0 : ℝ) ∈ interior S := by
    have h0 : e.toHomeomorph 0 ∈ e.toHomeomorph '' interior K := ⟨0, hint, rfl⟩
    rw [e.toHomeomorph.image_interior] at h0
    simpa [e, S] using h0
  have hS_ne : S.Nonempty := ⟨0, interior_subset hS_int⟩
  have hS_bb : BddBelow S := hS_comp.bddBelow
  have hS_ba : BddAbove S := hS_comp.bddAbove
  set u : ℝ := sInf S
  set v : ℝ := sSup S
  have hu : u ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_bb
  have hv : v ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_ba
  have hS_eq : S = Set.Icc u v := by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hS_bb ht, le_csSup hS_ba ht⟩
    · exact hS_conv.ordConnected.out hu hv
  have hnhds : S ∈ nhds (0 : ℝ) := mem_interior_iff_mem_nhds.mp hS_int
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  have hneg_mem : -(ε / 2) ∈ S := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hpos_mem : ε / 2 ∈ S := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hu_lt : u < 0 := lt_of_le_of_lt (csInf_le hS_bb hneg_mem) (by linarith)
  have hv_gt : 0 < v := lt_of_lt_of_le (half_pos hε) (le_csSup hS_ba hpos_mem)
  refine ⟨-u, v, neg_pos.mpr hu_lt, hv_gt, ?_⟩
  ext x
  have hx_iff : x ∈ K ↔ e x ∈ S := e.injective.mem_set_image.symm
  rw [hx_iff, hS_eq, neg_neg]
  rfl

private lemma funkVolume_fin1_Icc {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    funkVolume {x : E 1 | x 0 ∈ Set.Icc (-a) b} 0 r =
      Real.log (((a + (1 - Real.exp (-r)) * b) * (b + (1 - Real.exp (-r)) * a)) /
        (a * b * Real.exp (-r) ^ 2)) := by
  set K : Set (E 1) := {x : E 1 | x 0 ∈ Set.Icc (-a) b}
  set lam : ℝ := 1 - Real.exp (-r)
  have hlam : 0 < lam := one_sub_exp_neg_pos hr
  have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
  set I : Set ℝ := Set.Icc (-(lam * a)) (lam * b)
  set B : Set (E 1) := Set.univ.pi (fun _ : Fin 1 => I)
  have hfb : forwardBall K 0 r = B := by
    ext x
    simp only [forwardBall, K, B, I, Set.mem_image, Set.mem_univ_pi, Set.mem_ofPred_eq,
      Set.mem_Icc, zero_add, sub_zero]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩ i
      fin_cases i
      simp only [Pi.smul_apply, smul_eq_mul]
      change -(lam * a) ≤ lam * y 0 ∧ lam * y 0 ≤ lam * b
      constructor <;> nlinarith
    · intro hx
      have hx0 := hx 0
      refine ⟨fun _ => lam⁻¹ * x 0, ⟨?_, ?_⟩, ?_⟩
      · have h2 : lam * (-a) ≤ x 0 := by linarith [hx0.1]
        calc -a = lam⁻¹ * (lam * (-a)) := by field_simp
          _ ≤ lam⁻¹ * x 0 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlam.le)
      · calc lam⁻¹ * x 0 ≤ lam⁻¹ * (lam * b) := mul_le_mul_of_nonneg_left hx0.2 (inv_nonneg.mpr hlam.le)
          _ = b := by field_simp
      · ext i
        fin_cases i
        simp only [Pi.smul_apply, smul_eq_mul]
        change lam * (lam⁻¹ * x 0) = x 0
        field_simp
  have hpol : ∀ x ∈ B,
      (volume (polarAt K x)).toReal = 1 / (a + x 0) + 1 / (b - x 0) := by
    intro x hx
    have hx0 : -(lam * a) ≤ x 0 ∧ x 0 ≤ lam * b := hx 0 (Set.mem_univ 0)
    have hax : 0 < a + x 0 := by
      have : a - lam * a = a * Real.exp (-r) := by simp only [lam]; ring
      nlinarith [hx0.1]
    have hbx : 0 < b - x 0 := by
      have : b - lam * b = b * Real.exp (-r) := by simp only [lam]; ring
      nlinarith [hx0.2]
    have hpeq : polarAt K x =
        Set.univ.pi (fun _ : Fin 1 => Set.Icc (-(1 / (a + x 0))) (1 / (b - x 0))) := by
      ext y
      simp only [polarAt, dot, K, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc,
        Fin.sum_univ_one, Pi.sub_apply]
      constructor
      · intro hy i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        constructor
        · have h1 := hy (fun _ => -a) ⟨le_rfl, by linarith⟩
          have h1' : -(y 0) * (a + x 0) ≤ 1 := by linarith
          have h2 : -(y 0) ≤ 1 / (a + x 0) := (le_div_iff₀ hax).mpr h1'
          linarith
        · have h1 := hy (fun _ => b) ⟨by linarith, le_rfl⟩
          exact (le_div_iff₀ hbx).mpr h1
      · intro hy z ⟨hz1, hz2⟩
        have hy0 := hy 0
        by_cases hys : 0 ≤ y 0
        · calc y 0 * (z 0 - x 0) ≤ y 0 * (b - x 0) := by nlinarith
            _ ≤ (1 / (b - x 0)) * (b - x 0) := by nlinarith [hy0.2]
            _ = 1 := by field_simp
        · push Not at hys
          have hyn : -(y 0) ≤ 1 / (a + x 0) := by linarith [hy0.1]
          calc y 0 * (z 0 - x 0) = (-y 0) * (x 0 - z 0) := by ring
            _ ≤ (-y 0) * (a + x 0) := by nlinarith
            _ ≤ (1 / (a + x 0)) * (a + x 0) := by nlinarith
            _ = 1 := by field_simp
    rw [hpeq, MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc, ENNReal.toReal_ofReal]
    · ring
    · have : 0 < 1 / (b - x 0) := one_div_pos.mpr hbx
      have : 0 < 1 / (a + x 0) := one_div_pos.mpr hax
      linarith
  unfold funkVolume
  rw [hfb]
  have hmeas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [setIntegral_congr_fun hmeas hpol, ← MeasureTheory.integral_indicator hmeas]
  let g : ℝ → ℝ := fun t => 1 / (a + t) + 1 / (b - t)
  have hind : B.indicator (fun x : E 1 => 1 / (a + x 0) + 1 / (b - x 0)) =
      fun x : E 1 => ∏ i : Fin 1, I.indicator g (x i) := by
    funext x
    rw [Fin.prod_univ_one]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx 0 (Set.mem_univ 0))]
    · rw [Set.indicator_of_notMem hx]
      have hx0 : x 0 ∉ I := by
        intro hmem
        apply hx
        intro i _
        fin_cases i
        exact hmem
      rw [Set.indicator_of_notMem hx0]
  rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_pow, Fintype.card_fin, pow_one,
    MeasureTheory.integral_indicator measurableSet_Icc]
  exact integral_inv_add_sub ha hb hr

private lemma funkVolume_simplex_one {r : ℝ} (hr : 0 < r) :
    funkVolume (simplex 1) (barycenter 1) r = 2 * Real.log (2 * Real.exp r - 1) := by
  rw [funkVolume_translate]
  have hshift : (fun y : E 1 => y - barycenter 1) '' simplex 1 =
      {x : E 1 | x 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
    ext x
    simp only [simplex, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, Fin.sum_univ_one]
    constructor
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      have h0 : 0 ≤ y 0 := hy0 0
      simp only [Pi.sub_apply, barycenter]
      constructor <;> norm_num <;> linarith
    · rintro ⟨hx1, hx2⟩
      refine ⟨fun _ => x 0 + 1 / 2, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        linarith
      · linarith
      · ext i
        fin_cases i
        simp only [Pi.sub_apply, barycenter]
        norm_num
  rw [hshift, funkVolume_fin1_Icc (by norm_num) (by norm_num) hr,
    log_ratio_eq_of_eq (by norm_num)]

private lemma dim1_bound (K : Set (E 1)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hint : (0 : E 1) ∈ interior K) {r : ℝ} (hr : 0 < r) :
    funkVolume (simplex 1) (barycenter 1) r ≤ funkVolume K 0 r ∧
    ((∀ x : E 1, x ∈ K ↔ -x ∈ K) →
      (2 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ 1 ≤
        funkVolume K 0 r) := by
  rcases compact_convex_fin1_eq_Icc K hconv hcomp hint with ⟨a, b, ha, hb, rfl⟩
  have hval := funkVolume_fin1_Icc ha hb hr
  have hge := log_ratio_ge ha hb hr
  have hbound : 2 * Real.log (2 * Real.exp r - 1) ≤
      funkVolume {x : E 1 | x 0 ∈ Set.Icc (-a) b} 0 r := by
    rw [hval]
    exact hge
  refine ⟨?_, fun _ => ?_⟩
  · rw [funkVolume_simplex_one hr]
    exact hbound
  · simpa using hbound

/-! ### Section 3: Exact Funk volume of all centrally symmetric parallelotopes -/

private lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) :
    volume {y : E n | y i = 0} = 0 := by
  have heq : {y : E n | y i = 0} =
      Set.univ.pi (fun j : Fin n => if j = i then ({0} : Set ℝ) else Set.univ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hy j
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simp [hj]
    · intro hy
      simpa using hy i
  rw [heq, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma volume_axes_union_zero (n : ℕ) :
    volume (⋃ i : Fin n, {y : E n | y i = 0}) = 0 :=
  measure_iUnion_null (fun i => volume_coord_eq_zero i)

private lemma volume_weightedBall_eq_mul_openSimplex {n : ℕ} {p q : E n}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    volume (weightedBall p q) =
      ENNReal.ofReal (∏ i : Fin n, ((p i)⁻¹ + (q i)⁻¹)) * volume (openSimplex n) := by
  let Z : Set (E n) := ⋃ i : Fin n, {y : E n | y i = 0}
  have hZ : volume Z = 0 := volume_axes_union_zero n
  let O : (Fin n → Bool) → Set (E n) :=
    fun ε => {y : E n | ∀ i, if ε i then 0 < y i else y i < 0}
  let A : (Fin n → Bool) → Set (E n) := fun ε => weightedBall p q ∩ O ε
  have hdiff_sub : weightedBall p q \ (⋃ ε, A ε) ⊆ Z := by
    intro y hy
    by_contra hyZ
    have hne : ∀ i, y i ≠ 0 := by
      intro i h0
      exact hyZ (Set.mem_iUnion.mpr ⟨i, h0⟩)
    let ε : Fin n → Bool := fun i => decide (0 < y i)
    apply hy.2
    refine Set.mem_iUnion.mpr ⟨ε, hy.1, fun i => ?_⟩
    by_cases hpos : 0 < y i
    · simp [ε, hpos]
    · have hlt : y i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne i)
      simp [ε, hpos, hlt]
  have hvol_eq : volume (weightedBall p q) = volume (⋃ ε, A ε) := by
    apply le_antisymm
    · calc volume (weightedBall p q)
          ≤ volume ((⋃ ε, A ε) ∪ (weightedBall p q \ ⋃ ε, A ε)) :=
            measure_mono (fun y hy => by
              by_cases h : y ∈ ⋃ ε, A ε
              · exact Or.inl h
              · exact Or.inr ⟨hy, h⟩)
        _ ≤ volume (⋃ ε, A ε) + volume (weightedBall p q \ ⋃ ε, A ε) := measure_union_le _ _
        _ ≤ volume (⋃ ε, A ε) + volume Z := add_le_add le_rfl (measure_mono hdiff_sub)
        _ = volume (⋃ ε, A ε) := by rw [hZ, add_zero]
    · exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro ε₁ ε₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    funext i
    have h1 := hy₁.2 i
    have h2 := hy₂.2 i
    cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i <;> simp_all <;> linarith
  have hmeas_wb : MeasurableSet (weightedBall p q) := by
    have hcont : Continuous (fun y : E n =>
        ∑ i, if 0 ≤ y i then y i * p i else (-y i) * q i) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have hterm : (fun y : E n => if 0 ≤ y i then y i * p i else (-y i) * q i) =
          fun y : E n => max (y i * p i) ((-y i) * q i) := by
        funext y
        by_cases hy : 0 ≤ y i
        · simp only [hy, ↓reduceIte]
          symm
          apply max_eq_left
          have hp' := hp i
          have hq' := hq i
          nlinarith
        · simp only [hy, ↓reduceIte]
          symm
          apply max_eq_right
          have hp' := hp i
          have hq' := hq i
          nlinarith
      rw [hterm]
      exact ((continuous_apply i).mul continuous_const).max
        (((continuous_apply i).neg).mul continuous_const)
    exact isClosed_le hcont continuous_const |>.measurableSet
  have hmeas_A : ∀ ε, MeasurableSet (A ε) := by
    intro ε
    refine hmeas_wb.inter ?_
    have hO : O ε = ⋂ i : Fin n, {y : E n | if ε i then 0 < y i else y i < 0} := by
      ext y; simp [O]
    rw [hO]
    refine MeasurableSet.iInter fun i => ?_
    cases hε : ε i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isOpen_lt (continuous_apply i) continuous_const).measurableSet
    · simp only [↓reduceIte]
      exact (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have hA_vol : ∀ ε : Fin n → Bool,
      volume (A ε) =
        ENNReal.ofReal (∏ i : Fin n, if ε i then (p i)⁻¹ else (q i)⁻¹) *
          volume (openSimplex n) := by
    intro ε
    let d : Fin n → ℝ := fun i => if ε i then (p i)⁻¹ else -(q i)⁻¹
    let T : E n →ₗ[ℝ] E n := Matrix.toLin' (Matrix.diagonal d)
    have hT_apply : ∀ u i, T u i = d i * u i := by
      intro u i
      simp [T, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    have hA_eq : A ε = T '' openSimplex n := by
      ext y
      constructor
      · rintro ⟨hy_wb, hy_O⟩
        let u : E n := fun i => if ε i then y i * p i else (-y i) * q i
        refine ⟨u, ⟨?_, ?_⟩, ?_⟩
        · intro i
          have hi := hy_O i
          cases hε : ε i
          · simp only [u, hε, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            have hq' := hq i
            nlinarith
          · simp only [u, hε, ↓reduceIte] at hi ⊢
            exact mul_pos hi (hp i)
        · have hsum : ∑ i, u i =
              ∑ i, if 0 ≤ y i then y i * p i else (-y i) * q i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hy_O i
            cases hε : ε i
            · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hi
              have hnot : ¬ (0 ≤ y i) := not_le.mpr hi
              simp [u, hε, hnot]
            · simp only [hε, ↓reduceIte] at hi
              have hle : 0 ≤ y i := hi.le
              simp [u, hε, hle]
          rw [hsum]
          exact hy_wb
        · ext i
          rw [hT_apply]
          cases hε : ε i
          · simp only [d, u, hε, Bool.false_eq_true, ↓reduceIte]
            have hqne : q i ≠ 0 := ne_of_gt (hq i)
            field_simp
          · simp only [d, u, hε, ↓reduceIte]
            have hpne : p i ≠ 0 := ne_of_gt (hp i)
            field_simp
      · rintro ⟨u, ⟨hu_pos, hu_sum⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have hsum : (∑ i, if 0 ≤ T u i then T u i * p i else (-T u i) * q i) =
              ∑ i, u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hT_apply]
            cases hε : ε i
            · simp only [d, hε, Bool.false_eq_true, ↓reduceIte]
              have hlt : -(q i)⁻¹ * u i < 0 := by
                have := hu_pos i
                have := inv_pos.mpr (hq i)
                nlinarith
              have hnot : ¬ (0 ≤ -(q i)⁻¹ * u i) := not_le.mpr hlt
              simp only [hnot, ↓reduceIte]
              have hqne : q i ≠ 0 := ne_of_gt (hq i)
              field_simp
            · simp only [d, hε, ↓reduceIte]
              have hge : 0 ≤ (p i)⁻¹ * u i := mul_nonneg (inv_nonneg.mpr (hp i).le) (hu_pos i).le
              simp only [hge, ↓reduceIte]
              have hpne : p i ≠ 0 := ne_of_gt (hp i)
              field_simp
          change (∑ i, if 0 ≤ T u i then T u i * p i else (-T u i) * q i) ≤ 1
          rw [hsum]
          exact hu_sum
        · intro i
          rw [hT_apply]
          cases hε : ε i
          · simp only [d, hε, Bool.false_eq_true, ↓reduceIte]
            have := hu_pos i
            have := inv_pos.mpr (hq i)
            nlinarith
          · simp only [d, hε, ↓reduceIte]
            exact mul_pos (inv_pos.mpr (hp i)) (hu_pos i)
    rw [hA_eq, Measure.addHaar_image_linearMap]
    congr 2
    rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hε : ε i
    · simp only [d, hε, Bool.false_eq_true, ↓reduceIte, abs_neg]
      exact abs_of_pos (inv_pos.mpr (hq i))
    · simp only [d, hε, ↓reduceIte]
      exact abs_of_pos (inv_pos.mpr (hp i))
  rw [hvol_eq, measure_iUnion hdisj hmeas_A, tsum_fintype]
  simp_rw [hA_vol]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 2
    have hprod : (∏ i : Fin n, ((p i)⁻¹ + (q i)⁻¹)) =
        ∏ i : Fin n, ∑ b : Bool, (if b then (p i)⁻¹ else (q i)⁻¹) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [hprod, Fintype.prod_sum]
  · intro ε _
    refine Finset.prod_nonneg fun i _ => ?_
    cases ε i <;> simp [inv_nonneg.mpr (hp i).le, inv_nonneg.mpr (hq i).le]

private lemma volume_openSimplex {n : ℕ} (hn : 0 < n) :
    volume (openSimplex n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hball_eq : weightedBall (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) =
      {x : E n | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} := by
    ext y
    simp only [weightedBall, Set.mem_ofPred_eq, Real.rpow_one, div_one]
    have hsum : (∑ i : Fin n, if 0 ≤ y i then y i * 1 else -y i * 1) = ∑ i : Fin n, |y i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hy : 0 ≤ y i
      · simp [hy, abs_of_nonneg hy]
      · simp [hy, abs_of_neg (not_le.mp hy)]
    rw [hsum]
  have hvol_l1 : volume (weightedBall (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ))) =
      ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [hball_eq, MeasureTheory.volume_sum_rpow_le (Fin n) le_rfl (1 : ℝ)]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin, div_one]
    have hg2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) :=
      Real.Gamma_nat_eq_factorial n
    rw [hg2, hgn, mul_one]
  have hvol_prod := volume_weightedBall_eq_mul_openSimplex
    (p := fun _ : Fin n => (1 : ℝ)) (q := fun _ : Fin n => (1 : ℝ))
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  have hprod2 : (∏ _i : Fin n, ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹)) = (2 : ℝ) ^ n := by
    simp
    norm_num
  rw [hprod2] at hvol_prod
  have heq : ENNReal.ofReal ((2 : ℝ) ^ n) * volume (openSimplex n) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
    rw [← hvol_prod, hvol_l1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hne0 : ENNReal.ofReal ((2 : ℝ) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnetop : ENNReal.ofReal ((2 : ℝ) ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hne0 hnetop).mp heq

private lemma volume_weightedBall_toReal {n : ℕ} (hn : 0 < n) {p q : E n}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    (volume (weightedBall p q)).toReal =
      (1 / (n.factorial : ℝ)) * ∏ i : Fin n, ((p i)⁻¹ + (q i)⁻¹) := by
  rw [volume_weightedBall_eq_mul_openSimplex hp hq, volume_openSimplex hn,
    ← ENNReal.ofReal_mul]
  · rw [ENNReal.toReal_ofReal]
    · ring
    · refine mul_nonneg ?_ (by positivity)
      exact Finset.prod_nonneg fun i _ => add_nonneg (inv_nonneg.mpr (hp i).le)
        (inv_nonneg.mpr (hq i).le)
  · exact Finset.prod_nonneg fun i _ => add_nonneg (inv_nonneg.mpr (hp i).le)
      (inv_nonneg.mpr (hq i).le)

private lemma forwardBall_unitCube (n : ℕ) {r : ℝ} (hr : 0 < r) :
    forwardBall (unitCube n) 0 r =
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(1 - Real.exp (-r))) (1 - Real.exp (-r))) := by
  set lam : ℝ := 1 - Real.exp (-r)
  have hlam : 0 < lam := one_sub_exp_neg_pos hr
  ext x
  simp only [forwardBall, unitCube, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc,
    zero_add, sub_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hyi := hy i
    constructor <;> nlinarith
  · intro hx
    refine ⟨fun i => lam⁻¹ * x i, fun i => ?_, ?_⟩
    · have hxi := hx i
      constructor
      · calc (-1 : ℝ) = lam⁻¹ * (-lam) := by field_simp
          _ ≤ lam⁻¹ * x i := mul_le_mul_of_nonneg_left hxi.1 (inv_nonneg.mpr hlam.le)
      · calc lam⁻¹ * x i ≤ lam⁻¹ * lam := mul_le_mul_of_nonneg_left hxi.2 (inv_nonneg.mpr hlam.le)
          _ = 1 := by field_simp
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      change lam * (lam⁻¹ * x i) = x i
      field_simp

private lemma polarAt_unitCube {n : ℕ} {x : E n} :
    polarAt (unitCube n) x = weightedBall (fun i => 1 - x i) (fun i => 1 + x i) := by
  ext y
  simp only [polarAt, dot, unitCube, weightedBall, Set.mem_ofPred_eq, Set.mem_univ_pi,
    Set.mem_Icc, Pi.sub_apply]
  constructor
  · intro hy
    let z : E n := fun i => if 0 ≤ y i then 1 else -1
    have hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1 := by
      intro i
      by_cases h : 0 ≤ y i <;> simp [z, h]
    have h1 := hy z hz
    have hsum : (∑ i, y i * (z i - x i)) =
        ∑ i, if 0 ≤ y i then y i * (1 - x i) else (-y i) * (1 + x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ y i
      · simp [z, h]
      · simp [z, h]; ring
    rwa [hsum] at h1
  · intro hy z hz
    calc ∑ i, y i * (z i - x i)
        ≤ ∑ i, if 0 ≤ y i then y i * (1 - x i) else (-y i) * (1 + x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hzi := hz i
          by_cases h : 0 ≤ y i
          · simp only [h, ↓reduceIte]
            nlinarith
          · simp only [h, ↓reduceIte]
            nlinarith
      _ ≤ 1 := hy

private lemma funkVolume_unitCube {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    funkVolume (unitCube n) 0 r =
      (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n := by
  set lam : ℝ := 1 - Real.exp (-r)
  have hlam : 0 < lam := one_sub_exp_neg_pos hr
  have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
  set I : Set ℝ := Set.Icc (-lam) lam
  set B : Set (E n) := Set.pi Set.univ (fun _ : Fin n => I)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hfb : forwardBall (unitCube n) 0 r = B := forwardBall_unitCube n hr
  have hvol_on : ∀ x ∈ B,
      (volume (polarAt (unitCube n) x)).toReal =
        (1 / (n.factorial : ℝ)) * ∏ i : Fin n, ((1 - x i)⁻¹ + (1 + x i)⁻¹) := by
    intro x hx
    have hpos : ∀ i, 0 < 1 - x i ∧ 0 < 1 + x i := by
      intro i
      have hxi : -lam ≤ x i ∧ x i ≤ lam := hx i (Set.mem_univ i)
      constructor <;> simp only [lam] at hxi <;> linarith
    rw [polarAt_unitCube,
      volume_weightedBall_toReal hn (fun i => (hpos i).1) (fun i => (hpos i).2)]
  unfold funkVolume
  rw [hfb, setIntegral_congr_fun hB_meas hvol_on, integral_const_mul]
  let g : ℝ → ℝ := fun t => (1 - t)⁻¹ + (1 + t)⁻¹
  have hind : ∀ x : E n,
      B.indicator (fun x : E n => ∏ i : Fin n, g (x i)) x =
        ∏ i : Fin n, I.indicator g (x i) := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [B, Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [← MeasureTheory.integral_indicator hB_meas]
  have heq_fn : B.indicator (fun x : E n => ∏ i : Fin n, g (x i)) =
      fun x : E n => ∏ i : Fin n, I.indicator g (x i) := funext hind
  change (1 / (n.factorial : ℝ)) * ∫ x : E n, B.indicator (fun x : E n => ∏ i : Fin n, g (x i)) x = _
  rw [heq_fn, MeasureTheory.integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
    MeasureTheory.integral_indicator measurableSet_Icc]
  have h1d : ∫ t in I, g t = 2 * Real.log (2 * Real.exp r - 1) := by
    have hg_eq : ∫ t in I, g t =
        ∫ t in Set.Icc (-((1 - Real.exp (-r)) * 1)) ((1 - Real.exp (-r)) * 1),
          (1 / (1 + t) + 1 / (1 - t)) := by
      simp only [I, lam, g, mul_one]
      congr 1
      ext t
      ring
    rw [hg_eq, integral_inv_add_sub zero_lt_one zero_lt_one hr,
      log_ratio_eq_of_eq zero_lt_one]
  rw [h1d, mul_pow]
  ring

private lemma funkVolume_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) (K : Set (E n)) (r : ℝ)
    (hfb_meas : MeasurableSet (forwardBall K 0 r)) :
    funkVolume (L '' K) 0 r = funkVolume K 0 r := by
  have hfb : forwardBall (L '' K) 0 r = L '' forwardBall K 0 r := by
    ext u
    simp only [forwardBall, Set.mem_image, zero_add, sub_zero]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(1 - Real.exp (-r)) • y, ⟨y, hy, rfl⟩, L.map_smul _ _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨L y, ⟨y, hy, rfl⟩, (L.map_smul _ _).symm⟩
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (L : E n →ₗ[ℝ] E n)
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (L.symm : E n →ₗ[ℝ] E n)
  have hAB : A * B = 1 := by
    simp only [A, B, ← LinearMap.toMatrix'_comp]
    have hcomp : (L : E n →ₗ[ℝ] E n).comp (L.symm : E n →ₗ[ℝ] E n) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    simp only [A, B, ← LinearMap.toMatrix'_comp]
    have hcomp : (L.symm : E n →ₗ[ℝ] E n).comp (L : E n →ₗ[ℝ] E n) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let Ladj : E n →ₗ[ℝ] E n := Matrix.toLin' A.transpose
  let LinvAdj : E n →ₗ[ℝ] E n := Matrix.toLin' B.transpose
  have hL_mulVec : ∀ w : E n, L w = A.mulVec w := by
    intro w
    simp [A, LinearMap.toMatrix'_mulVec]
  have hdot_adj : ∀ y w : E n, dot y (L w) = dot (Ladj y) w := by
    intro y w
    change dotProduct y (L w) = dotProduct (Ladj y) w
    rw [hL_mulVec, Matrix.dotProduct_mulVec]
    simp only [Ladj, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  have hcancel1 : ∀ y : E n, Ladj (LinvAdj y) = y := by
    intro y
    simp only [Ladj, LinvAdj, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hBA, Matrix.transpose_one, Matrix.one_mulVec]
  have hcancel2 : ∀ y : E n, LinvAdj (Ladj y) = y := by
    intro y
    simp only [Ladj, LinvAdj, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
  have hpol : ∀ x : E n, polarAt (L '' K) (L x) = LinvAdj '' polarAt K x := by
    intro x
    ext y
    simp only [polarAt, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      refine ⟨Ladj y, fun z hz => ?_, hcancel2 y⟩
      have h1 := hy (L z) ⟨z, hz, rfl⟩
      rw [← map_sub L z x, hdot_adj] at h1
      exact h1
    · rintro ⟨w, hw, rfl⟩ z ⟨z', hz', rfl⟩
      rw [← map_sub L z' x, hdot_adj, hcancel1]
      exact hw z' hz'
  have hdet_mul : LinearMap.det (L : E n →ₗ[ℝ] E n) * LinearMap.det (L.symm : E n →ₗ[ℝ] E n) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (L : E n →ₗ[ℝ] E n).comp (L.symm : E n →ₗ[ℝ] E n) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  have hdet_ne : LinearMap.det (L : E n →ₗ[ℝ] E n) ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  have hdet_invAdj : LinearMap.det LinvAdj = (LinearMap.det (L : E n →ₗ[ℝ] E n))⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_transpose]
    have hBdet : Matrix.det B = LinearMap.det (L.symm : E n →ₗ[ℝ] E n) := by
      simp [B]
    rw [hBdet]
    exact eq_inv_of_mul_eq_one_right hdet_mul
  let e : E n ≃L[ℝ] E n := L.toContinuousLinearEquiv
  have he_coe : (e : E n → E n) = L := rfl
  have he_det : (e : E n →L[ℝ] E n).det = LinearMap.det (L : E n →ₗ[ℝ] E n) := rfl
  unfold funkVolume
  rw [hfb, ← he_coe,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hfb_meas
      (fun x _ => e.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn]
  refine setIntegral_congr_fun hfb_meas fun x _ => ?_
  rw [he_coe, he_det, hpol x, Measure.addHaar_image_linearMap, hdet_invAdj, abs_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), one_mul]

private lemma parallelotope_eq {n : ℕ} (hn : 0 < n) (L : E n ≃ₗ[ℝ] E n)
    {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n =
      funkVolume (L '' unitCube n) 0 r := by
  have hmeas : MeasurableSet (forwardBall (unitCube n) 0 r) := by
    rw [forwardBall_unitCube n hr]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [funkVolume_linearEquiv L (unitCube n) r hmeas, funkVolume_unitCube hn hr]

end OMA.P_arxiv_2306_09268_R1_H1

theorem OMA.solution : OMA.R_arxiv_2306_09268_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro K hconv hcomp hint r hr
    exact OMA.P_arxiv_2306_09268_R1_H1.dim1_bound K hconv hcomp hint hr
  · intro n hn L r hr
    exact OMA.P_arxiv_2306_09268_R1_H1.parallelotope_eq hn L hr
