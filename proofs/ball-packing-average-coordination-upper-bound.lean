import OMAStatements.S_ball_packing_average_coordination_upper_bound

namespace BallPackingAvgCoord

open OMA.S_ball_packing_average_coordination_upper_bound
open MvPolynomial

-- ============================================================================
-- Section 1: Packing geometry and double counting
-- ============================================================================

private lemma dist_ge_of_disjoint_ball {x y : E3} {rx ry : ℝ} (hrx : 0 < rx) (hry : 0 < ry)
    (hdisj : Disjoint (Metric.ball x rx) (Metric.ball y ry)) :
    rx + ry ≤ dist x y := by
  by_contra hlt
  push Not at hlt
  by_cases hxy : x = y
  · subst hxy
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball_self hrx) (Metric.mem_ball_self hry)
  · set d := dist x y with hd_def
    have hd : 0 < d := dist_pos.mpr hxy
    set lo := max 0 (d - ry)
    set hi := min d rx
    have hlo_lt_hi : lo < hi := by
      simp only [lo, hi, max_lt_iff, lt_min_iff]
      exact ⟨⟨hd, by linarith⟩, ⟨hrx, by linarith⟩⟩
    let s := (lo + hi) / 2
    have hlo_lt_s : lo < s := by dsimp only [s]; linarith
    have hs_lt_hi : s < hi := by dsimp only [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_lt (le_max_left _ _) hlo_lt_s
    have hs_lt_rx : s < rx := lt_of_lt_of_le hs_lt_hi (min_le_right _ _)
    have hs_lt_d : s < d := lt_of_lt_of_le hs_lt_hi (min_le_left _ _)
    have hd_sub_s_lt_ry : d - s < ry := by
      have : d - ry < s := lt_of_le_of_lt (le_max_right _ _) hlo_lt_s
      linarith
    set p : E3 := x + (s / d) • (y - x)
    have hpx : dist p x < rx := by
      rw [dist_eq_norm]
      have : p - x = (s / d) • (y - x) := by simp [p]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, ← hd_def]
      have : s / d * d = s := div_mul_cancel₀ s (ne_of_gt hd)
      linarith
    have hpy : dist p y < ry := by
      rw [dist_eq_norm]
      have : p - y = ((s - d) / d) • (y - x) := by
        simp only [p]
        rw [sub_div, div_self (ne_of_gt hd), sub_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd)),
          ← dist_eq_norm, dist_comm, ← hd_def]
      have : -((s - d) / d) * d = d - s := by field_simp [ne_of_gt hd]; ring
      linarith
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr hpx) (Metric.mem_ball.mpr hpy)

private lemma dist_eq_of_touching {n : ℕ} {c : Fin n → E3} {r : Fin n → ℝ}
    (hp : IsPacking c r) {i j : Fin n} (hne : i ≠ j)
    (ht : (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty) :
    dist (c i) (c j) = r i + r j := by
  have hge : r i + r j ≤ dist (c i) (c j) :=
    dist_ge_of_disjoint_ball (hp.1 i) (hp.1 j) (hp.2 i j hne)
  obtain ⟨z, hzi, hzj⟩ := ht
  have hle : dist (c i) (c j) ≤ r i + r j := by
    calc dist (c i) (c j) ≤ dist (c i) z + dist z (c j) := dist_triangle _ _ _
      _ = dist z (c i) + dist z (c j) := by rw [dist_comm (c i) z]
      _ ≤ r i + r j := add_le_add (Metric.mem_closedBall.mp hzi) (Metric.mem_closedBall.mp hzj)
  linarith

private lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma ip_bound_of_tangent {c0 c1 c2 : E3} {r0 r1 r2 : ℝ}
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : dist c1 c0 = r1 + r0) (h2 : dist c2 c0 = r2 + r0) (h12 : r1 + r2 ≤ dist c1 c2) :
    let w1 : E3 := (r1 + r0)⁻¹ • (c1 - c0)
    let w2 : E3 := (r2 + r0)⁻¹ • (c2 - c0)
    let ρ1 := r1 / r0
    let ρ2 := r2 / r0
    (w1 0 ^ 2 + w1 1 ^ 2 + w1 2 ^ 2 = 1) ∧
    (w2 0 ^ 2 + w2 1 ^ 2 + w2 2 ^ 2 = 1) ∧
    (-1 ≤ w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) ∧
    (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2 ≤ (1 + ρ1 + ρ2 - ρ1 * ρ2) / (1 + ρ1 + ρ2 + ρ1 * ρ2)) := by
  intro w1 w2 ρ1 ρ2
  have hw1_norm : ‖w1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, h1]
    exact inv_mul_cancel₀ (by positivity)
  have hw2_norm : ‖w2‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, h2]
    exact inv_mul_cancel₀ (by positivity)
  have hw1_sq : w1 0 ^ 2 + w1 1 ^ 2 + w1 2 ^ 2 = 1 := by
    rw [← e3_norm_sq, hw1_norm, one_pow]
  have hw2_sq : w2 0 ^ 2 + w2 1 ^ 2 + w2 2 ^ 2 = 1 := by
    rw [← e3_norm_sq, hw2_norm, one_pow]
  refine ⟨hw1_sq, hw2_sq, ?_, ?_⟩
  · have hadd : 0 ≤ (w1 0 + w2 0) ^ 2 + (w1 1 + w2 1) ^ 2 + (w1 2 + w2 2) ^ 2 := by positivity
    nlinarith
  · have hdiff : c1 - c2 = (r1 + r0) • w1 - (r2 + r0) • w2 := by
      simp only [w1, w2, smul_smul, mul_inv_cancel₀ (show r1 + r0 ≠ 0 by positivity),
                 mul_inv_cancel₀ (show r2 + r0 ≠ 0 by positivity), one_smul]
      abel
    have hsq : (r1 + r2) ^ 2 ≤ ‖c1 - c2‖ ^ 2 := by
      rw [← dist_eq_norm]
      nlinarith
    rw [hdiff, e3_norm_sq] at hsq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hsq
    have hexp :
        ((r1 + r0) * w1 0 - (r2 + r0) * w2 0) ^ 2 +
        ((r1 + r0) * w1 1 - (r2 + r0) * w2 1) ^ 2 +
        ((r1 + r0) * w1 2 - (r2 + r0) * w2 2) ^ 2 =
        (r1 + r0) ^ 2 * (w1 0 ^ 2 + w1 1 ^ 2 + w1 2 ^ 2) +
        (r2 + r0) ^ 2 * (w2 0 ^ 2 + w2 1 ^ 2 + w2 2 ^ 2) -
        2 * (r1 + r0) * (r2 + r0) * (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) := by ring
    rw [hexp, hw1_sq, hw2_sq] at hsq
    have hkey : 2 * (r1 + r0) * (r2 + r0) * (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) ≤
        2 * r0 ^ 2 + 2 * r0 * r1 + 2 * r0 * r2 - 2 * r1 * r2 := by
      linarith
    have hden : 0 < 1 + ρ1 + ρ2 + ρ1 * ρ2 := by positivity
    rw [le_div_iff₀ hden]
    have hden_eq : (1 + ρ1 + ρ2 + ρ1 * ρ2) * r0 ^ 2 = (r1 + r0) * (r2 + r0) := by
      simp only [ρ1, ρ2]; field_simp [ne_of_gt hr0]; ring
    have hnum_eq : (1 + ρ1 + ρ2 - ρ1 * ρ2) * r0 ^ 2 = r0 ^ 2 + r0 * r1 + r0 * r2 - r1 * r2 := by
      simp only [ρ1, ρ2]; field_simp [ne_of_gt hr0]
    have hr0_sq : 0 < r0 ^ 2 := by positivity
    have hmul : (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) * (1 + ρ1 + ρ2 + ρ1 * ρ2) * (2 * r0 ^ 2) ≤
        (1 + ρ1 + ρ2 - ρ1 * ρ2) * (2 * r0 ^ 2) := by
      calc (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) * (1 + ρ1 + ρ2 + ρ1 * ρ2) * (2 * r0 ^ 2)
          = 2 * ((1 + ρ1 + ρ2 + ρ1 * ρ2) * r0 ^ 2) * (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) := by ring
        _ = 2 * (r1 + r0) * (r2 + r0) * (w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2) := by rw [hden_eq]; ring
        _ ≤ 2 * r0 ^ 2 + 2 * r0 * r1 + 2 * r0 * r2 - 2 * r1 * r2 := hkey
        _ = 2 * ((1 + ρ1 + ρ2 - ρ1 * ρ2) * r0 ^ 2) := by rw [hnum_eq]; ring
        _ = (1 + ρ1 + ρ2 - ρ1 * ρ2) * (2 * r0 ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)

open scoped Classical in
private lemma avg_kiss_bound {n : ℕ} {c : Fin n → E3} {r : Fin n → ℝ}
    (hp : IsPacking c r) (g : ℝ → ℝ) (B : ℝ)
    (hpair : ∀ x > 0, 2 ≤ g x + g x⁻¹)
    (hlocal : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
          j ≠ i ∧ (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty),
        g (r j / r i)) ≤ B) :
    (twiceContacts c r : ℝ) ≤ B * n := by
  set T : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    p.1 ≠ p.2 ∧ (Metric.closedBall (c p.1) (r p.1) ∩ Metric.closedBall (c p.2) (r p.2)).Nonempty
  have h1 : 2 * (twiceContacts c r : ℝ) ≤ ∑ p ∈ T, (g (r p.2 / r p.1) + g (r p.1 / r p.2)) := by
    have hcard : 2 * (twiceContacts c r : ℝ) = ∑ _p ∈ T, (2 : ℝ) := by
      simp [twiceContacts, T, mul_comm]
    rw [hcard]
    refine Finset.sum_le_sum fun p _ => ?_
    have hpos : 0 < r p.2 / r p.1 := div_pos (hp.1 p.2) (hp.1 p.1)
    have hinv : (r p.2 / r p.1)⁻¹ = r p.1 / r p.2 := inv_div _ _
    rw [← hinv]
    exact hpair _ hpos
  have hswap : ∑ p ∈ T, g (r p.1 / r p.2) = ∑ p ∈ T, g (r p.2 / r p.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hpT
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hpT ⊢
      exact ⟨hpT.1.symm, by rw [Set.inter_comm]; exact hpT.2⟩
    · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hpT
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hpT ⊢
      exact ⟨hpT.1.symm, by rw [Set.inter_comm]; exact hpT.2⟩
    · intro _ _; rfl
  rw [Finset.sum_add_distrib, hswap, ← two_mul] at h1
  have hfiber : ∑ p ∈ T, g (r p.2 / r p.1) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n =>
        j ≠ i ∧ (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty),
        g (r j / r i) := by
    simp only [T, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp [hij, hij.symm]
    · simp [hij, ne_comm]
  have hsum : ∑ p ∈ T, g (r p.2 / r p.1) ≤ B * n := by
    rw [hfiber]
    calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hlocal i
      _ = B * n := by simp [mul_comm]
  linarith

-- ============================================================================
-- Section 2: Schoenberg PSD for Legendre polynomials via Fischer inner product
-- ============================================================================

private noncomputable def fischerWeight (α : Fin 3 →₀ ℕ) : ℝ :=
  ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℕ)

private noncomputable def fischer (p q : MvPolynomial (Fin 3) ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * q.coeff α * fischerWeight α

private lemma fischer_eq_sum (p q : MvPolynomial (Fin 3) ℝ) (s : Finset (Fin 3 →₀ ℕ))
    (hp : p.support ⊆ s) :
    fischer p q = ∑ α ∈ s, p.coeff α * q.coeff α * fischerWeight α := by
  unfold fischer
  apply Finset.sum_subset hp
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα]
  ring

private lemma fischer_symm (p q : MvPolynomial (Fin 3) ℝ) : fischer p q = fischer q p := by
  rw [fischer_eq_sum p q (p.support ∪ q.support) Finset.subset_union_left,
      fischer_eq_sum q p (p.support ∪ q.support) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun α _ => by ring

private lemma fischer_add_left (p₁ p₂ q : MvPolynomial (Fin 3) ℝ) :
    fischer (p₁ + p₂) q = fischer p₁ q + fischer p₂ q := by
  have hs : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := MvPolynomial.support_add
  rw [fischer_eq_sum (p₁ + p₂) q (p₁.support ∪ p₂.support) hs,
      fischer_eq_sum p₁ q (p₁.support ∪ p₂.support) Finset.subset_union_left,
      fischer_eq_sum p₂ q (p₁.support ∪ p₂.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_add]; ring

private lemma fischer_smul_left (a : ℝ) (p q : MvPolynomial (Fin 3) ℝ) :
    fischer (C a * p) q = a * fischer p q := by
  have hs : (C a * p).support ⊆ p.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    rw [MvPolynomial.coeff_C_mul] at hα
    exact fun h => hα (by rw [h, mul_zero])
  rw [fischer_eq_sum (C a * p) q p.support hs, fischer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_C_mul]; ring

private lemma fischer_zero_left (q : MvPolynomial (Fin 3) ℝ) : fischer 0 q = 0 := by
  simp [fischer]

private lemma fischer_sum_left {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 3) ℝ)
    (q : MvPolynomial (Fin 3) ℝ) :
    fischer (∑ i ∈ s, g i) q = ∑ i ∈ s, fischer (g i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, fischer_add_left, ih, Finset.sum_insert ha]

private lemma fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin 3) ℝ)
    (g : ι → MvPolynomial (Fin 3) ℝ) :
    fischer p (∑ i ∈ s, g i) = ∑ i ∈ s, fischer p (g i) := by
  rw [fischer_symm, fischer_sum_left]
  exact Finset.sum_congr rfl fun _ _ => fischer_symm _ _

private lemma fischer_self_nonneg (p : MvPolynomial (Fin 3) ℝ) : 0 ≤ fischer p p := by
  unfold fischer fischerWeight
  refine Finset.sum_nonneg fun α _ => ?_
  have h1 : 0 ≤ p.coeff α * p.coeff α := mul_self_nonneg _
  have h2 : (0 : ℝ) ≤ ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℕ) := Nat.cast_nonneg _
  exact mul_nonneg h1 h2

private lemma fischerWeight_single_add (i : Fin 3) (α : Fin 3 →₀ ℕ) :
    fischerWeight (α + Finsupp.single i 1) = ((α i + 1 : ℕ) : ℝ) * fischerWeight α := by
  unfold fischerWeight
  fin_cases i <;> simp [Nat.factorial_succ] <;> ring

private lemma fischer_X_mul_left (i : Fin 3) (p q : MvPolynomial (Fin 3) ℝ) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  have h1 : (X i * p).support ⊆ p.support.image (· + Finsupp.single i 1) := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul'] at hβ
    split_ifs at hβ with h
    · rw [Finset.mem_image]
      refine ⟨β - Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hβ, ?_⟩
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj
        have hle : 1 ≤ β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
        omega
      · omega
    · exact absurd rfl hβ
  rw [fischer_eq_sum (X i * p) q _ h1]
  rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
  unfold fischer
  refine Finset.sum_congr rfl fun α _ => ?_
  have hX : (X i * p).coeff (α + Finsupp.single i 1) = p.coeff α := by
    rw [mul_comm, MvPolynomial.coeff_mul_X]
  rw [hX, fischerWeight_single_add, MvPolynomial.coeff_pderiv]
  push_cast
  ring

private noncomputable def R2 : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

private noncomputable def laplacian (q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  pderiv 0 (pderiv 0 q) + pderiv 1 (pderiv 1 q) + pderiv 2 (pderiv 2 q)

private lemma laplacian_add (p q : MvPolynomial (Fin 3) ℝ) :
    laplacian (p + q) = laplacian p + laplacian q := by
  unfold laplacian; simp only [map_add]; ring

private lemma laplacian_smul (a : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    laplacian (C a * p) = C a * laplacian p := by
  have hp : ∀ (i : Fin 3) (q : MvPolynomial (Fin 3) ℝ), pderiv i (C a * q) = C a * pderiv i q :=
    fun i q => by simp [Derivation.leibniz]
  unfold laplacian
  simp only [hp]
  ring

private lemma laplacian_zero : laplacian 0 = 0 := by simp [laplacian]

private lemma laplacian_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 3) ℝ) :
    laplacian (∑ i ∈ s, g i) = ∑ i ∈ s, laplacian (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplacian_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, laplacian_add, ih, Finset.sum_insert ha]

private lemma fischer_R2_mul_left (p q : MvPolynomial (Fin 3) ℝ) :
    fischer (R2 * p) q = fischer p (laplacian q) := by
  unfold R2 laplacian
  have hmul : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * p =
      X 0 * (X 0 * p) + X 1 * (X 1 * p) + X 2 * (X 2 * p) := by ring
  rw [hmul, fischer_add_left, fischer_add_left]
  rw [fischer_X_mul_left, fischer_X_mul_left, fischer_X_mul_left,
      fischer_X_mul_left, fischer_X_mul_left, fischer_X_mul_left]
  rw [fischer_symm p, fischer_symm p, fischer_symm p, ← fischer_add_left, ← fischer_add_left, fischer_symm]

private lemma fischer_R2_pow_mul_right (j : ℕ) (p q : MvPolynomial (Fin 3) ℝ) :
    fischer p (R2 ^ j * q) = fischer (laplacian^[j] p) q := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, fischer_symm, fischer_R2_mul_left, fischer_symm, ih, Function.iterate_succ_apply]

private noncomputable def linForm (x : E3) : MvPolynomial (Fin 3) ℝ :=
  C (x 0) * X 0 + C (x 1) * X 1 + C (x 2) * X 2

private lemma pderiv_linForm (i : Fin 3) (x : E3) : pderiv i (linForm x) = C (x i) := by
  unfold linForm
  fin_cases i <;> simp [pderiv_X]

private lemma pderiv_linForm_pow (i : Fin 3) (x : E3) (m : ℕ) :
    pderiv i (linForm x ^ m) = C ((m : ℝ) * x i) * linForm x ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Derivation.leibniz_pow, pderiv_linForm]
    simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_natCast]
    push_cast
    ring

private lemma laplacian_linForm_pow (x : E3) (m : ℕ) :
    laplacian (linForm x ^ m) =
      C ((m : ℝ) * ((m : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * linForm x ^ (m - 2) := by
  cases m with
  | zero => simp [laplacian]
  | succ m =>
    cases m with
    | zero => simp [laplacian, pderiv_linForm]
    | succ m =>
      unfold laplacian
      simp only [pderiv_linForm_pow, Nat.add_sub_cancel, Derivation.leibniz, pderiv_C, smul_eq_mul]
      simp only [map_mul, map_add, map_pow, map_natCast, map_sub, map_one]
      push_cast
      ring

private lemma laplacian_iter_linForm_pow (x : E3) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (j m : ℕ)
    (hjm : 2 * j ≤ m) :
    laplacian^[j] (linForm x ^ m) =
      C ((m.factorial : ℝ) / ((m - 2 * j).factorial : ℝ)) * linForm x ^ (m - 2 * j) := by
  induction j generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mul_zero, Nat.sub_zero]
    have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [div_self hf, map_one, one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply, laplacian_linForm_pow, hx, mul_one]
    have hjm' : 2 * j ≤ m - 2 := by omega
    have h1 : ∀ t (a : ℝ) (p : MvPolynomial (Fin 3) ℝ),
        laplacian^[t] (C a * p) = C a * laplacian^[t] p := by
      intro t
      induction t with
      | zero => intros; rfl
      | succ t iht => intro a p; rw [Function.iterate_succ_apply, laplacian_smul, iht, ← Function.iterate_succ_apply]
    rw [h1, ih (m - 2) hjm']
    have hsub : m - 2 - 2 * j = m - 2 * (j + 1) := by omega
    rw [hsub, ← mul_assoc, ← map_mul]
    congr 2
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hf : ((r + 2 - 2 * (j + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp [hf, hrf]
    ring

private lemma fischer_linForm_pow (x y : E3) (m : ℕ) :
    fischer (linForm x ^ m) (linForm y ^ m) =
      (m.factorial : ℝ) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ m := by
  induction m with
  | zero =>
    simp [fischer, fischerWeight, MvPolynomial.support_one]
  | succ m ih =>
    rw [pow_succ']
    have hsplit : linForm x * linForm x ^ m =
        C (x 0) * (X 0 * linForm x ^ m) + C (x 1) * (X 1 * linForm x ^ m) +
        C (x 2) * (X 2 * linForm x ^ m) := by unfold linForm; ring
    rw [hsplit, fischer_add_left, fischer_add_left,
        fischer_smul_left, fischer_smul_left, fischer_smul_left,
        fischer_X_mul_left, fischer_X_mul_left, fischer_X_mul_left]
    simp only [pderiv_linForm_pow, Nat.add_sub_cancel]
    rw [fischer_symm _ (C _ * _), fischer_smul_left, fischer_symm,
        fischer_symm _ (C _ * _), fischer_smul_left, fischer_symm,
        fischer_symm _ (C _ * _), fischer_smul_left, fischer_symm, ih]
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma pderiv_R2 (i : Fin 3) : pderiv i R2 = 2 * X i := by
  unfold R2
  fin_cases i <;> simp [Derivation.leibniz_pow, pderiv_X]

private lemma pderiv_R2_pow (i : Fin 3) (j : ℕ) :
    pderiv i (R2 ^ j) = C (2 * (j : ℝ)) * X i * R2 ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Derivation.leibniz_pow, pderiv_R2]
    simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_ofNat, map_natCast]
    push_cast
    ring

private lemma laplacian_mul (p q : MvPolynomial (Fin 3) ℝ) :
    laplacian (p * q) = laplacian p * q +
      2 * (pderiv 0 p * pderiv 0 q + pderiv 1 p * pderiv 1 q + pderiv 2 p * pderiv 2 q) +
      p * laplacian q := by
  unfold laplacian
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

private lemma laplacian_R2_pow (j : ℕ) :
    laplacian (R2 ^ j) = C ((2 * (j : ℝ)) * (2 * (j : ℝ) + 1)) * R2 ^ (j - 1) := by
  cases j with
  | zero => simp [laplacian]
  | succ j =>
    cases j with
    | zero =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      have h2C : (2 : MvPolynomial (Fin 3) ℝ) = C 2 := (map_ofNat C 2).symm
      have h0 : pderiv (0 : Fin 3) (pderiv 0 R2) = C 2 := by
        rw [pderiv_R2, h2C]; simp [Derivation.leibniz, pderiv_X]
      have h1 : pderiv (1 : Fin 3) (pderiv 1 R2) = C 2 := by
        rw [pderiv_R2, h2C]; simp [Derivation.leibniz, pderiv_X]
      have h2 : pderiv (2 : Fin 3) (pderiv 2 R2) = C 2 := by
        rw [pderiv_R2, h2C]; simp [Derivation.leibniz, pderiv_X]
      unfold laplacian
      rw [pow_one, h0, h1, h2, ← map_add, ← map_add]
      congr 1
      norm_num
    | succ j =>
      unfold laplacian
      simp only [pderiv_R2_pow, Nat.add_sub_cancel, Derivation.leibniz, pderiv_C, pderiv_X,
                 Pi.single_apply, smul_eq_mul]
      simp only [map_mul, map_add, map_ofNat, map_natCast, map_one]
      have hR : R2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := rfl
      have hpow : R2 ^ (j + 1) = R2 * R2 ^ j := pow_succ' R2 j
      rw [hpow, hR]
      push_cast
      ring

private lemma laplacian_R2_pow_mul_linForm_pow (x : E3) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (j m : ℕ) :
    laplacian (R2 ^ j * linForm x ^ m) =
      C ((2 * (j : ℝ)) * (2 * (j : ℝ) + 2 * (m : ℝ) + 1)) * (R2 ^ (j - 1) * linForm x ^ m) +
      C ((m : ℝ) * ((m : ℝ) - 1)) * (R2 ^ j * linForm x ^ (m - 2)) := by
  rw [laplacian_mul, laplacian_R2_pow, laplacian_linForm_pow, hx, mul_one]
  cases m with
  | zero =>
    simp only [pow_zero, map_zero, Nat.cast_zero, mul_zero, zero_sub, zero_mul, add_zero, mul_one]
    simp
  | succ m =>
    simp only [pderiv_R2_pow, pderiv_linForm_pow, Nat.add_sub_cancel]
    have hL : linForm x ^ (m + 1) = linForm x * linForm x ^ m := pow_succ' _ _
    have hLdef : linForm x = C (x 0) * X 0 + C (x 1) * X 1 + C (x 2) * X 2 := rfl
    simp only [map_mul, map_add, map_ofNat, map_natCast, map_one, map_sub]
    rw [hL, hLdef]
    push_cast
    ring

private noncomputable def legCoeff (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => - legCoeff k j * ((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ) /
      (2 * ((j + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 2 * (j : ℝ) - 1))

private noncomputable def harmonicPoly (k : ℕ) (x : E3) : MvPolynomial (Fin 3) ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1), C (legCoeff k j) * (R2 ^ j * linForm x ^ (k - 2 * j))

private lemma laplacian_harmonicPoly (k : ℕ) (x : E3) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    laplacian (harmonicPoly k x) = 0 := by
  unfold harmonicPoly
  rw [laplacian_sum]
  have hstep :
      ∑ j ∈ Finset.range (k / 2 + 1), laplacian (C (legCoeff k j) * (R2 ^ j * linForm x ^ (k - 2 * j))) =
      (∑ j ∈ Finset.range (k / 2 + 1),
        C (legCoeff k j) * (C (2 * (j : ℝ) * (2 * (j : ℝ) + 2 * ((k - 2 * j : ℕ) : ℝ) + 1)) *
          (R2 ^ (j - 1) * linForm x ^ (k - 2 * j)))) +
      (∑ j ∈ Finset.range (k / 2 + 1),
        C (legCoeff k j) * (C (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1)) *
          (R2 ^ j * linForm x ^ (k - 2 * j - 2)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [laplacian_smul, laplacian_R2_pow_mul_linForm_pow x hx, mul_add]
  rw [hstep]
  have hfirst :
      ∑ j ∈ Finset.range (k / 2 + 1),
        C (legCoeff k j) * (C (2 * (j : ℝ) * (2 * (j : ℝ) + 2 * ((k - 2 * j : ℕ) : ℝ) + 1)) *
          (R2 ^ (j - 1) * linForm x ^ (k - 2 * j))) =
      ∑ j ∈ Finset.range (k / 2),
        C (legCoeff k (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 2 * (j : ℝ) - 1))) *
          (R2 ^ j * linForm x ^ (k - 2 * j - 2)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hle : 2 * (j + 1) ≤ k := by omega
    have hsub : k - 2 * (j + 1) = k - 2 * j - 2 := by omega
    have hcast : ((k - 2 * (j + 1) : ℕ) : ℝ) = (k : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul, hcast, hsub]
    congr 2
    push_cast
    ring
  have hsecond :
      ∑ j ∈ Finset.range (k / 2 + 1),
        C (legCoeff k j) * (C (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1)) *
          (R2 ^ j * linForm x ^ (k - 2 * j - 2))) =
      ∑ j ∈ Finset.range (k / 2),
        C (legCoeff k j * ((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ)) *
          (R2 ^ j * linForm x ^ (k - 2 * j - 2)) := by
    rw [Finset.sum_range_succ]
    have hlast : (((k - 2 * (k / 2) : ℕ) : ℝ) * (((k - 2 * (k / 2) : ℕ) : ℝ) - 1)) = 0 := by
      have hrem : k - 2 * (k / 2) = 0 ∨ k - 2 * (k / 2) = 1 := by omega
      rcases hrem with h | h <;> simp [h]
    rw [hlast, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 : 1 ≤ k - 2 * j := by omega
    rw [← mul_assoc, ← map_mul, Nat.cast_sub h1]
    push_cast
    ring
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← add_mul, ← map_add]
  have hden : (2 * ((j + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 2 * (j : ℝ) - 1)) ≠ 0 := by
    have hk : (2 * j + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * j + 2 ≤ k by omega)
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < 2 * (k : ℝ) - 2 * (j : ℝ) - 1 := by linarith
    positivity
  have hcancel : legCoeff k (j + 1) * (2 * ((j + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 2 * (j : ℝ) - 1)) +
      legCoeff k j * ((k - 2 * j : ℕ) : ℝ) * ((k - 2 * j - 1 : ℕ) : ℝ) = 0 := by
    simp only [legCoeff]
    rw [div_mul_cancel₀ _ hden]
    ring
  rw [hcancel, map_zero, zero_mul]

private noncomputable def monicLegendre (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1), legCoeff k j * t ^ (k - 2 * j)

private lemma fischer_harmonicPoly (k : ℕ) (x y : E3)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) :
    fischer (harmonicPoly k x) (harmonicPoly k y) =
      (k.factorial : ℝ) * monicLegendre k (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
  have hleft : fischer (harmonicPoly k x) (harmonicPoly k y) =
      fischer (linForm x ^ k) (harmonicPoly k y) := by
    have hsplit : harmonicPoly k x =
        (∑ j ∈ Finset.range (k / 2),
          C (legCoeff k (j + 1)) * (R2 ^ (j + 1) * linForm x ^ (k - 2 * (j + 1)))) +
        linForm x ^ k := by
      unfold harmonicPoly
      rw [Finset.sum_range_succ']
      have h0 : legCoeff k 0 = 1 := rfl
      rw [h0]
      simp only [map_one, pow_zero, mul_zero, Nat.sub_zero, one_mul]
    rw [hsplit, fischer_add_left]
    have hrest : fischer (∑ j ∈ Finset.range (k / 2),
        C (legCoeff k (j + 1)) * (R2 ^ (j + 1) * linForm x ^ (k - 2 * (j + 1))))
        (harmonicPoly k y) = 0 := by
      rw [fischer_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [fischer_smul_left, pow_succ', mul_assoc, fischer_R2_mul_left,
          laplacian_harmonicPoly k y hy, fischer_symm, fischer_zero_left, mul_zero]
    rw [hrest, zero_add]
  rw [hleft]
  unfold harmonicPoly monicLegendre
  rw [fischer_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjm : 2 * j ≤ k := by omega
  rw [fischer_symm, fischer_smul_left, fischer_symm, fischer_R2_pow_mul_right,
      laplacian_iter_linForm_pow x hx j k hjm, fischer_smul_left, fischer_linForm_pow]
  have hf : ((k - 2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf]

private noncomputable def legendre (k : ℕ) (t : ℝ) : ℝ :=
  ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * 2 ^ k) * monicLegendre k t

private lemma schoenberg_legendre_psd {ι : Type*} (s : Finset ι) (k : ℕ)
    (w : ι → E3) (hw : ∀ i ∈ s, (w i) 0 ^ 2 + (w i) 1 ^ 2 + (w i) 2 ^ 2 = 1) (v : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, v i * v j * legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
  have hmonic : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, v i * v j *
      monicLegendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
    have h0 : 0 ≤ fischer (∑ i ∈ s, C (v i) * harmonicPoly k (w i))
        (∑ j ∈ s, C (v j) * harmonicPoly k (w j)) := fischer_self_nonneg _
    rw [fischer_sum_left] at h0
    have h1 : ∑ i ∈ s, fischer (C (v i) * harmonicPoly k (w i)) (∑ j ∈ s, C (v j) * harmonicPoly k (w j)) =
        (k.factorial : ℝ) * ∑ i ∈ s, ∑ j ∈ s, v i * v j *
          monicLegendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [fischer_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [fischer_smul_left, fischer_symm, fischer_smul_left, fischer_symm,
          fischer_harmonicPoly k (w i) (w j) (hw i hi) (hw j hj)]
      ring
    rw [h1] at h0
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact nonneg_of_mul_nonneg_right h0 hfac
  have hrew : ∑ i ∈ s, ∑ j ∈ s, v i * v j *
        legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
      (((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * 2 ^ k)) *
        ∑ i ∈ s, ∑ j ∈ s, v i * v j *
          monicLegendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
    simp only [legendre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact mul_nonneg (by positivity) hmonic

private def leg256 {R : Type*} [CommRing R] : ℕ → R → R
  | 0, _ => 256
  | 1, t => 256 * t
  | 2, t => 128 * (3 * t ^ 2 - 1)
  | 3, t => 128 * (5 * t ^ 3 - 3 * t)
  | 4, t => 32 * (35 * t ^ 4 - 30 * t ^ 2 + 3)
  | 5, t => 32 * (63 * t ^ 5 - 70 * t ^ 3 + 15 * t)
  | 6, t => 16 * (231 * t ^ 6 - 315 * t ^ 4 + 105 * t ^ 2 - 5)
  | 7, t => 16 * (429 * t ^ 7 - 693 * t ^ 5 + 315 * t ^ 3 - 35 * t)
  | 8, t => 2 * (6435 * t ^ 8 - 12012 * t ^ 6 + 6930 * t ^ 4 - 1260 * t ^ 2 + 35)
  | 9, t => 2 * (12155 * t ^ 9 - 25740 * t ^ 7 + 18018 * t ^ 5 - 4620 * t ^ 3 + 315 * t)
  | 10, t => 46189 * t ^ 10 - 109395 * t ^ 8 + 90090 * t ^ 6 - 30030 * t ^ 4 + 3465 * t ^ 2 - 63
  | _ + 11, _ => 0

private lemma leg256_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (t : R) :
    φ (leg256 k t) = leg256 k (φ t) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 =>
    simp [leg256, map_ofNat]

private lemma leg256_eq (k : ℕ) (hk : k ≤ 10) (t : ℝ) :
    (256 : ℝ) * legendre k t = leg256 k t := by
  have h0 : ∀ m, legCoeff m 0 = 1 := fun _ => rfl
  interval_cases k <;>
    simp only [legendre, monicLegendre, leg256, Finset.sum_range_succ, Finset.range_zero,
               Finset.sum_empty, legCoeff, h0, Nat.factorial] <;>
    norm_num <;>
    ring

private lemma legendre_zero (t : ℝ) : legendre 0 t = 1 := by
  have h := leg256_eq 0 (by omega) t
  simp only [leg256] at h
  linarith

private lemma legendre_one (k : ℕ) (hk : k ≤ 10) : legendre k 1 = 1 := by
  have h := leg256_eq k hk 1
  interval_cases k <;> simp only [leg256] at h <;> linarith

private lemma natDegree_leg256_le (k : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) :
    (leg256 k p).natDegree ≤ 10 := by
  have hp10 : p.natDegree ≤ 10 := le_trans hp (by omega)
  have hd : ∀ (m : ℕ), m ≤ 10 → (p ^ m).natDegree ≤ 10 := fun m hm =>
    le_trans Polynomial.natDegree_pow_le (le_trans (Nat.mul_le_mul_left m hp) (by omega))
  have hc0 : ∀ (c : ℕ), (c : Polynomial ℝ).natDegree ≤ 10 := fun c => by
    rw [show (c : Polynomial ℝ) = Polynomial.C (c : ℝ) by simp]; simp
  have hcm : ∀ (c : ℕ) {q : Polynomial ℝ}, q.natDegree ≤ 10 → ((c : Polynomial ℝ) * q).natDegree ≤ 10 := by
    intro c q hq
    rw [show (c : Polynomial ℝ) = Polynomial.C (c : ℝ) by simp]
    exact le_trans (Polynomial.natDegree_C_mul_le (c : ℝ) q) hq
  have hadd : ∀ {a b : Polynomial ℝ}, a.natDegree ≤ 10 → b.natDegree ≤ 10 → (a + b).natDegree ≤ 10 :=
    fun ha hb => le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)
  have hsub : ∀ {a b : Polynomial ℝ}, a.natDegree ≤ 10 → b.natDegree ≤ 10 → (a - b).natDegree ≤ 10 :=
    fun ha hb => le_trans (Polynomial.natDegree_sub_le _ _) (max_le ha hb)
  match k with
  | 0 => simp only [leg256]; exact hc0 256
  | 1 => simp only [leg256]; exact hcm 256 hp10
  | 2 => simp only [leg256]; exact hcm 128 (hsub (hcm 3 (hd 2 (by omega))) (by simp))
  | 3 => simp only [leg256]; exact hcm 128 (hsub (hcm 5 (hd 3 (by omega))) (hcm 3 hp10))
  | 4 => simp only [leg256]; exact hcm 32 (hadd (hsub (hcm 35 (hd 4 (by omega))) (hcm 30 (hd 2 (by omega)))) (hc0 3))
  | 5 => simp only [leg256]; exact hcm 32 (hadd (hsub (hcm 63 (hd 5 (by omega))) (hcm 70 (hd 3 (by omega)))) (hcm 15 hp10))
  | 6 => simp only [leg256]; exact hcm 16 (hsub (hadd (hsub (hcm 231 (hd 6 (by omega))) (hcm 315 (hd 4 (by omega)))) (hcm 105 (hd 2 (by omega)))) (hc0 5))
  | 7 => simp only [leg256]; exact hcm 16 (hsub (hadd (hsub (hcm 429 (hd 7 (by omega))) (hcm 693 (hd 5 (by omega)))) (hcm 315 (hd 3 (by omega)))) (hcm 35 hp10))
  | 8 => simp only [leg256]; exact hcm 2 (hadd (hsub (hadd (hsub (hcm 6435 (hd 8 (by omega))) (hcm 12012 (hd 6 (by omega)))) (hcm 6930 (hd 4 (by omega)))) (hcm 1260 (hd 2 (by omega)))) (hc0 35))
  | 9 => simp only [leg256]; exact hcm 2 (hadd (hsub (hadd (hsub (hcm 12155 (hd 9 (by omega))) (hcm 25740 (hd 7 (by omega)))) (hcm 18018 (hd 5 (by omega)))) (hcm 4620 (hd 3 (by omega)))) (hcm 315 hp10))
  | 10 => simp only [leg256]; exact hsub (hadd (hsub (hadd (hsub (hcm 46189 (hd 10 (by omega))) (hcm 109395 (hd 8 (by omega)))) (hcm 90090 (hd 6 (by omega)))) (hcm 30030 (hd 4 (by omega)))) (hcm 3465 (hd 2 (by omega)))) (hc0 63)
  | _ + 11 => simp [leg256]

-- ============================================================================
-- Section 3: Chebyshev polynomials, L1 bounds, and unisolvent vanishing
-- ============================================================================

private def cheb {R : Type*} [CommRing R] : ℕ → R → R
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * cheb (n + 1) x - cheb n x

private lemma cheb_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (x : R) :
    φ (cheb n x) = cheb n (φ x) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      simp only [cheb, map_sub, map_mul, map_ofNat]
      rw [ih (n + 1) (by omega), ih n (by omega)]

private lemma cheb_cos (n : ℕ) (θ : ℝ) : cheb n (Real.cos θ) = Real.cos (n * θ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      simp only [cheb]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hadd := Real.cos_add ((n + 1 : ℕ) * θ) θ
      have hsub := Real.cos_sub ((n + 1 : ℕ) * θ) θ
      have h1 : ((n + 1 : ℕ) : ℝ) * θ + θ = ((n + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) * θ - θ = (n : ℝ) * θ := by push_cast; ring
      rw [h1] at hadd; rw [h2] at hsub; linarith

private lemma abs_cheb_le_one (n : ℕ) {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    |cheb n x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hlo hhi
  rw [← hcos, cheb_cos]
  exact Real.abs_cos_le_one _

private lemma cheb_one (n : ℕ) : cheb n (1 : ℝ) = 1 := by
  have h := cheb_cos n 0
  simp at h
  exact h

private lemma natDegree_cheb_le (n : ℕ) (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) :
    (cheb n p).natDegree ≤ n * d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]; exact hp
    | n + 2 =>
      simp only [cheb]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (2 * p).natDegree ≤ d := le_trans Polynomial.natDegree_mul_le (by simp; omega)
        have h2 := ih (n + 1) (by omega)
        calc (2 * p).natDegree + (cheb (n + 1) p).natDegree ≤ d + (n + 1) * d := add_le_add h1 h2
          _ = (n + 2) * d := by ring
      · exact le_trans (ih n (by omega)) (Nat.mul_le_mul_right d (by omega))

private lemma poly_eq_zero_of_eval_zero_on_finset (p : Polynomial ℝ) (S : Finset ℤ)
    (hdeg : p.natDegree < S.card) (hzero : ∀ z ∈ S, p.eval (z : ℝ) = 0) :
    ∀ x : ℝ, p.eval x = 0 := by
  have hp : p = 0 := by
    by_contra hne
    have hsub : S.image (fun z : ℤ => (z : ℝ)) ⊆ p.roots.toFinset := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨z, hzS, rfl⟩ := hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hzero z hzS
    have hcard_eq : (S.image (fun z : ℤ => (z : ℝ))).card = S.card :=
      Finset.card_image_of_injective S Int.cast_injective
    have hle1 : S.card ≤ p.roots.toFinset.card := hcard_eq ▸ Finset.card_le_card hsub
    have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    omega
  intro x; simp [hp]

private lemma vanish_3d_of_grid
    (F : ℝ → ℝ → ℝ → ℝ) (St Su Sv : Finset ℤ)
    (hpoly_t : ∀ u v : ℝ, ∃ p : Polynomial ℝ, p.natDegree < St.card ∧ ∀ t, p.eval t = F t u v)
    (hpoly_u : ∀ (t : ℤ) (v : ℝ), ∃ p : Polynomial ℝ, p.natDegree < Su.card ∧ ∀ u, p.eval u = F (t : ℝ) u v)
    (hpoly_v : ∀ (t u : ℤ), ∃ p : Polynomial ℝ, p.natDegree < Sv.card ∧ ∀ v, p.eval v = F (t : ℝ) (u : ℝ) v)
    (hgrid : ∀ t ∈ St, ∀ u ∈ Su, ∀ v ∈ Sv, F (t : ℝ) (u : ℝ) (v : ℝ) = 0) :
    ∀ t u v : ℝ, F t u v = 0 := by
  have h_tu_v : ∀ t ∈ St, ∀ u ∈ Su, ∀ v : ℝ, F (t : ℝ) (u : ℝ) v = 0 := by
    intro t ht u hu v
    obtain ⟨p, hdeg, heval⟩ := hpoly_v t u
    rw [← heval]
    exact poly_eq_zero_of_eval_zero_on_finset p Sv hdeg (fun w hw => by rw [heval]; exact hgrid t ht u hu w hw) v
  have h_t_uv : ∀ t ∈ St, ∀ u v : ℝ, F (t : ℝ) u v = 0 := by
    intro t ht u v
    obtain ⟨p, hdeg, heval⟩ := hpoly_u t v
    rw [← heval]
    exact poly_eq_zero_of_eval_zero_on_finset p Su hdeg (fun w hw => by rw [heval]; exact h_tu_v t ht w hw v) u
  intro t u v
  obtain ⟨p, hdeg, heval⟩ := hpoly_t u v
  rw [← heval]
  exact poly_eq_zero_of_eval_zero_on_finset p St hdeg (fun w hw => by rw [heval]; exact h_t_uv w hw u v) t

-- ============================================================================
-- Section 4: Clamping, 2-piecewise coordinates, and Theorem 4.4 assembly
-- ============================================================================

private lemma ip_clamp_le {ρ1 ρ2 : ℝ} (h1 : 1 / 3 ≤ ρ1) (h2 : 1 / 3 ≤ ρ2) :
    let u1 := if ρ1 ≤ 3 then 2 * (ρ1 - 1) / (ρ1 + 1) else 1
    let u2 := if ρ2 ≤ 3 then 2 * (ρ2 - 1) / (ρ2 + 1) else 1
    (-1 ≤ u1 ∧ u1 ≤ 1) ∧ (-1 ≤ u2 ∧ u2 ≤ 1) ∧
    (1 + ρ1 + ρ2 - ρ1 * ρ2) / (1 + ρ1 + ρ2 + ρ1 * ρ2) ≤ (4 - 2 * u1 - 2 * u2 - u1 * u2) / 8 := by
  have hu_bounds : ∀ {ρ : ℝ}, 1 / 3 ≤ ρ →
      let u := if ρ ≤ 3 then 2 * (ρ - 1) / (ρ + 1) else 1
      (-1 ≤ u ∧ u ≤ 1 ∧ (2 + u) / (2 - u) ≤ ρ ∧ 0 < (2 + u) / (2 - u)) := by
    intro ρ hρ
    dsimp only
    split_ifs with hle
    · have hp : 0 < ρ + 1 := by linarith
      have hlo : -1 ≤ 2 * (ρ - 1) / (ρ + 1) := by rw [le_div_iff₀ hp]; linarith
      have hhi : 2 * (ρ - 1) / (ρ + 1) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
      have hinv : (2 + 2 * (ρ - 1) / (ρ + 1)) / (2 - 2 * (ρ - 1) / (ρ + 1)) = ρ := by
        have hden : 2 - 2 * (ρ - 1) / (ρ + 1) = 4 / (ρ + 1) := by field_simp [ne_of_gt hp]; ring
        have hnum : 2 + 2 * (ρ - 1) / (ρ + 1) = 4 * ρ / (ρ + 1) := by field_simp [ne_of_gt hp]; ring
        rw [hnum, hden]; field_simp [ne_of_gt hp]
      rw [hinv]
      exact ⟨hlo, hhi, le_refl ρ, by linarith⟩
    · refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
      norm_num; linarith
  obtain ⟨h1lo, h1hi, h1le, h1pos⟩ := hu_bounds h1
  obtain ⟨h2lo, h2hi, h2le, h2pos⟩ := hu_bounds h2
  refine ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩, ?_⟩
  set u1 := if ρ1 ≤ 3 then 2 * (ρ1 - 1) / (ρ1 + 1) else 1
  set u2 := if ρ2 ≤ 3 then 2 * (ρ2 - 1) / (ρ2 + 1) else 1
  set r1 := (2 + u1) / (2 - u1)
  set r2 := (2 + u2) / (2 - u2)
  have hIc : (1 + r1 + r2 - r1 * r2) / (1 + r1 + r2 + r1 * r2) = (4 - 2 * u1 - 2 * u2 - u1 * u2) / 8 := by
    have hd1 : 2 - u1 ≠ 0 := by linarith
    have hd2 : 2 - u2 ≠ 0 := by linarith
    simp only [r1, r2]
    field_simp [hd1, hd2]
    ring
  rw [← hIc]
  have hd_orig : 0 < 1 + ρ1 + ρ2 + ρ1 * ρ2 := by positivity
  have hd_clamp : 0 < 1 + r1 + r2 + r1 * r2 := by positivity
  rw [div_le_div_iff₀ hd_orig hd_clamp]
  have ha : r1 * r2 ≤ ρ1 * ρ2 := mul_le_mul h1le h2le (le_of_lt h2pos) (by linarith)
  have hb : r1 * r2 * ρ1 ≤ ρ1 * ρ2 * r1 := by
    have : r1 * ρ1 * r2 ≤ r1 * ρ1 * ρ2 := mul_le_mul_of_nonneg_left h2le (by positivity)
    linarith
  have hc : r1 * r2 * ρ2 ≤ ρ1 * ρ2 * r2 := by
    have : r2 * ρ2 * r1 ≤ r2 * ρ2 * ρ1 := mul_le_mul_of_nonneg_left h1le (by positivity)
    linarith
  nlinarith

private lemma pair_ge_two_2piece (G0 G1 : ℝ → ℝ)
    (hG1_one : 2 ≤ G1 1)
    (hG0_one : 1 ≤ G0 1)
    (hpair : ∀ w : ℝ, -1 ≤ w → w ≤ 1 → 2 ≤ G0 w + G1 (-w)) :
    let g : ℝ → ℝ := fun ρ =>
      if ρ < 1 / 3 then 0
      else
        let u := if ρ ≤ 3 then 2 * (ρ - 1) / (ρ + 1) else 1
        if u ≤ 0 then G0 (2 * u + 1) else G1 (2 * u - 1)
    ∀ x : ℝ, 0 < x → 2 ≤ g x + g x⁻¹ := by
  intro g x hx
  by_cases hlo : x < 1 / 3
  · have hinv_gt : 3 < x⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hx]; linarith
    have hinv_not_lt : ¬ (x⁻¹ < 1 / 3) := by linarith
    have hinv_not_le : ¬ (x⁻¹ ≤ 3) := by linarith
    have hgx : g x = 0 := by simp only [g, hlo, ↓reduceIte]
    have hgi : g x⁻¹ = G1 1 := by
      simp only [g, hinv_not_lt, ↓reduceIte, hinv_not_le]; norm_num
    rw [hgx, hgi]; linarith
  · push Not at hlo
    by_cases hhi : 3 < x
    · have hinv_lt : x⁻¹ < 1 / 3 := by
        rw [inv_lt_comm₀ hx (by norm_num)]; linarith
      have hnot_le : ¬ (x ≤ 3) := by linarith
      have hgx : g x = G1 1 := by
        simp only [g, show ¬ (x < 1 / 3) by linarith, ↓reduceIte, hnot_le]; norm_num
      have hgi : g x⁻¹ = 0 := by simp only [g, hinv_lt, ↓reduceIte]
      rw [hgx, hgi]; linarith
    · push Not at hhi
      have hinv_lo : 1 / 3 ≤ x⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hx]; linarith
      have hinv_hi : x⁻¹ ≤ 3 := by
        rw [inv_le_comm₀ hx (by norm_num)]; linarith
      set u := 2 * (x - 1) / (x + 1)
      have hu_inv : 2 * (x⁻¹ - 1) / (x⁻¹ + 1) = -u := by
        simp only [u]
        have hx0 : x ≠ 0 := ne_of_gt hx
        have hp1 : x + 1 ≠ 0 := by linarith
        have hp2 : x⁻¹ + 1 ≠ 0 := by positivity
        field_simp [hx0, hp1, hp2]; ring
      have hgx : g x = if u ≤ 0 then G0 (2 * u + 1) else G1 (2 * u - 1) := by
        simp only [g, show ¬ (x < 1 / 3) by linarith, hhi, ↓reduceIte, u]
      have hgi : g x⁻¹ = if -u ≤ 0 then G0 (2 * (-u) + 1) else G1 (2 * (-u) - 1) := by
        simp only [g, show ¬ (x⁻¹ < 1 / 3) by linarith, hinv_hi, ↓reduceIte, hu_inv]
      have hu_lo : -1 ≤ u := by
        simp only [u]; rw [le_div_iff₀ (by linarith)]; linarith
      have hu_hi : u ≤ 1 := by
        simp only [u]; rw [div_le_iff₀ (by linarith)]; linarith
      rw [hgx, hgi]
      rcases lt_trichotomy u 0 with hlt | heq | hgt
      · have h1 : u ≤ 0 := le_of_lt hlt
        have h2 : ¬ (-u ≤ 0) := by linarith
        simp only [h1, h2, ↓reduceIte]
        have heqw : 2 * (-u) - 1 = -(2 * u + 1) := by ring
        rw [heqw]
        exact hpair (2 * u + 1) (by linarith) (by linarith)
      · rw [heq]; norm_num; linarith
      · have h1 : ¬ (u ≤ 0) := by linarith
        have h2 : -u ≤ 0 := by linarith
        simp only [h1, h2, ↓reduceIte]
        have heqw : 2 * u - 1 = -(2 * (-u) + 1) := by ring
        rw [heqw, add_comm]
        exact hpair (2 * (-u) + 1) (by linarith) (by linarith)

private lemma sdp_local_sum_le
    {ι α : Type*} (S : Finset ι) (d : ℕ) (B : ℝ) (hB : 0 < B)
    (G : α → ℝ) (F : ℕ → α → α → ℝ) (P : ℕ → ℝ → ℝ)
    (u : ι → α) (w : ι → E3)
    (hP0 : ∀ t, P 0 t = 1)
    (hP1 : ∀ k ∈ Finset.range (d + 1), P k 1 = 1)
    (hF0 : (∑ i ∈ S, G (u i)) ^ 2 / B ≤ ∑ i ∈ S, ∑ j ∈ S, F 0 (u i) (u j))
    (hFk : ∀ k ∈ Finset.range (d + 1), k ≠ 0 →
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2))
    (hf_off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∑ k ∈ Finset.range (d + 1), F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) ≤ 0)
    (hf_diag : ∀ i ∈ S,
      ∑ k ∈ Finset.range (d + 1), F k (u i) (u i) ≤ G (u i))
    (hw : ∀ i ∈ S, (w i) 0 ^ 2 + (w i) 1 ^ 2 + (w i) 2 ^ 2 = 1) :
    ∑ i ∈ S, G (u i) ≤ B := by
  classical
  have hlo : (∑ i ∈ S, G (u i)) ^ 2 / B ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ Finset.range (d + 1),
        F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
    have hswap :
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ Finset.range (d + 1),
          F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
        ∑ k ∈ Finset.range (d + 1), ∑ i ∈ S, ∑ j ∈ S,
          F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
      have h1 : ∀ i ∈ S,
          ∑ j ∈ S, ∑ k ∈ Finset.range (d + 1),
            F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
          ∑ k ∈ Finset.range (d + 1), ∑ j ∈ S,
            F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap, Finset.sum_range_succ']
    have h0 : ∑ i ∈ S, ∑ j ∈ S, F 0 (u i) (u j) * P 0 ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
        ∑ i ∈ S, ∑ j ∈ S, F 0 (u i) (u j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hP0, mul_one]
    have hrest : 0 ≤ ∑ k ∈ Finset.range d, ∑ i ∈ S, ∑ j ∈ S,
        F (k + 1) (u i) (u j) * P (k + 1) ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
      refine Finset.sum_nonneg fun k hk => hFk (k + 1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) (Nat.succ_ne_zero k)
    linarith
  have hhi : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ Finset.range (d + 1),
        F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) ≤
      ∑ i ∈ S, G (u i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc ∑ j ∈ S, ∑ k ∈ Finset.range (d + 1),
            F k (u i) (u j) * P k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2)
        ≤ ∑ j ∈ S, if j = i then G (u i) else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          split_ifs with hji
          · rw [hji]
            have h1 : (w i) 0 * (w i) 0 + (w i) 1 * (w i) 1 + (w i) 2 * (w i) 2 = 1 := by
              have := hw i hi; linarith
            rw [h1]
            have hsum : ∑ k ∈ Finset.range (d + 1), F k (u i) (u i) * P k 1 =
                ∑ k ∈ Finset.range (d + 1), F k (u i) (u i) :=
              Finset.sum_congr rfl fun k hk => by rw [hP1 k hk, mul_one]
            rw [hsum]
            exact hf_diag i hi
          · exact hf_off i hi j hj (Ne.symm hji)
      _ = G (u i) := by simp [hi]
  set s := ∑ i ∈ S, G (u i)
  have hsq : s ^ 2 / B ≤ s := le_trans hlo hhi
  have hmul : s ^ 2 ≤ s * B := (div_le_iff₀ hB).mp hsq
  by_cases hs : s ≤ 0
  · linarith
  · push Not at hs
    have : s * s ≤ s * B := by linarith
    exact le_of_mul_le_mul_left this hs

-- ============================================================================
-- Section 5: Polymorphic unrolled certificate structures and generic lemmas
-- ============================================================================

private structure T5 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ

private structure T6 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ

private structure T11 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  a9 : ℤ
  a10 : ℤ

private structure V3 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R

private structure V4 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

private structure V5 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R

private structure V6 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R

private structure V9 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R

private def T5.eval {R : Type*} [CommRing R] (p : T5) (t0 t1 t2 t3 t4 : R) : R :=
  (p.a0 : R) * t0 + (p.a1 : R) * t1 + (p.a2 : R) * t2 + (p.a3 : R) * t3 + (p.a4 : R) * t4

private def T6.eval {R : Type*} [CommRing R] (p : T6) (t0 t1 t2 t3 t4 t5 : R) : R :=
  (p.a0 : R) * t0 + (p.a1 : R) * t1 + (p.a2 : R) * t2 + (p.a3 : R) * t3 + (p.a4 : R) * t4 + (p.a5 : R) * t5

private def T11.eval {R : Type*} [CommRing R] (p : T11)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : R) : R :=
  (p.a0 : R) * t0 + (p.a1 : R) * t1 + (p.a2 : R) * t2 + (p.a3 : R) * t3 + (p.a4 : R) * t4 +
  (p.a5 : R) * t5 + (p.a6 : R) * t6 + (p.a7 : R) * t7 + (p.a8 : R) * t8 + (p.a9 : R) * t9 +
  (p.a10 : R) * t10

private def T11.natAbsSum (p : T11) : ℤ :=
  (Int.natAbs p.a0 : ℤ) + (Int.natAbs p.a1 : ℤ) + (Int.natAbs p.a2 : ℤ) + (Int.natAbs p.a3 : ℤ) +
  (Int.natAbs p.a4 : ℤ) + (Int.natAbs p.a5 : ℤ) + (Int.natAbs p.a6 : ℤ) + (Int.natAbs p.a7 : ℤ) +
  (Int.natAbs p.a8 : ℤ) + (Int.natAbs p.a9 : ℤ) + (Int.natAbs p.a10 : ℤ)

private def T11.natAbsTail (p : T11) : ℤ :=
  (Int.natAbs p.a1 : ℤ) + (Int.natAbs p.a2 : ℤ) + (Int.natAbs p.a3 : ℤ) + (Int.natAbs p.a4 : ℤ) +
  (Int.natAbs p.a5 : ℤ) + (Int.natAbs p.a6 : ℤ) + (Int.natAbs p.a7 : ℤ) + (Int.natAbs p.a8 : ℤ) +
  (Int.natAbs p.a9 : ℤ) + (Int.natAbs p.a10 : ℤ)

private def V5.evalCheb {R : Type*} [CommRing R] (v : V5 ℤ) (w : R) : R :=
  (v.c0 : R) * cheb 0 w + (v.c1 : R) * cheb 1 w + (v.c2 : R) * cheb 2 w +
  (v.c3 : R) * cheb 3 w + (v.c4 : R) * cheb 4 w

private def V3.dot {R : Type*} [CommRing R] (a b : V3 R) : R :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2

private def V4.dot {R : Type*} [CommRing R] (a b : V4 R) : R :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3

private def V6.dot {R : Type*} [CommRing R] (a b : V6 R) : R :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4 + a.c5 * b.c5

private def V9.dot {R : Type*} [CommRing R] (a b : V9 R) : R :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4 +
  a.c5 * b.c5 + a.c6 * b.c6 + a.c7 * b.c7 + a.c8 * b.c8

private def V3.map {R S : Type*} (φ : R → S) (v : V3 R) : V3 S := ⟨φ v.c0, φ v.c1, φ v.c2⟩
private def V4.map {R S : Type*} (φ : R → S) (v : V4 R) : V4 S := ⟨φ v.c0, φ v.c1, φ v.c2, φ v.c3⟩
private def V6.map {R S : Type*} (φ : R → S) (v : V6 R) : V6 S := ⟨φ v.c0, φ v.c1, φ v.c2, φ v.c3, φ v.c4, φ v.c5⟩
private def V9.map {R S : Type*} (φ : R → S) (v : V9 R) : V9 S :=
  ⟨φ v.c0, φ v.c1, φ v.c2, φ v.c3, φ v.c4, φ v.c5, φ v.c6, φ v.c7, φ v.c8⟩

private def sumSq1 {R : Type*} [CommRing R] (u : R) : List R → R
  | [] => 0
  | s :: rest => let v := u * s; v * v + sumSq1 u rest

private def sumSq3 {R : Type*} [CommRing R] (u : V3 R) : List (V3 R) → R
  | [] => 0
  | s :: rest => let v := V3.dot u s; v * v + sumSq3 u rest

private def sumSq4 {R : Type*} [CommRing R] (u : V4 R) : List (V4 R) → R
  | [] => 0
  | s :: rest => let v := V4.dot u s; v * v + sumSq4 u rest

private def sumSq6 {R : Type*} [CommRing R] (u : V6 R) : List (V6 R) → R
  | [] => 0
  | s :: rest => let v := V6.dot u s; v * v + sumSq6 u rest

private def sumSq9 {R : Type*} [CommRing R] (u : V9 R) : List (V9 R) → R
  | [] => 0
  | s :: rest => let v := V9.dot u s; v * v + sumSq9 u rest

private def sumSqEdge {R : Type*} [CommRing R] (u1 v1 : R) (uv12 uv21 : V6 R) : List (V6 R) → R
  | [] => 0
  | s :: rest =>
    let p1 := V6.dot uv12 s
    let p2 := V6.dot uv21 s
    u1 * (p1 * p1) + v1 * (p2 * p2) + sumSqEdge u1 v1 uv12 uv21 rest

private def sumSq1D {R : Type*} [CommRing R] (w : R) : List (V5 ℤ) → R
  | [] => 0
  | v :: rest => let val := V5.evalCheb v w; val * val + sumSq1D w rest

private def sumFac {R : Type*} [CommRing R] (p1 p2 : Bool) (w1 w2 : R) : List (V5 ℤ × V5 ℤ) → R
  | [] => 0
  | pair :: rest =>
    let a := if p1 then pair.2.evalCheb w1 else pair.1.evalCheb w1
    let b := if p2 then pair.2.evalCheb w2 else pair.1.evalCheb w2
    a * b + sumFac p1 p2 w1 w2 rest

private def evalChebList {R : Type*} [CommRing R] (x : R) : List (ℕ × ℤ) → R
  | [] => 0
  | p :: rest => (p.2 : R) * cheb p.1 x + evalChebList x rest

-- Homomorphism lemmas for all evaluators
private lemma T5.eval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : T5)
    (t0 t1 t2 t3 t4 : R) :
    φ (p.eval t0 t1 t2 t3 t4) = p.eval (φ t0) (φ t1) (φ t2) (φ t3) (φ t4) := by
  simp [T5.eval]

private lemma T6.eval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : T6)
    (t0 t1 t2 t3 t4 t5 : R) :
    φ (p.eval t0 t1 t2 t3 t4 t5) = p.eval (φ t0) (φ t1) (φ t2) (φ t3) (φ t4) (φ t5) := by
  simp [T6.eval]

private lemma T11.eval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : T11)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : R) :
    φ (p.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10) =
      p.eval (φ t0) (φ t1) (φ t2) (φ t3) (φ t4) (φ t5) (φ t6) (φ t7) (φ t8) (φ t9) (φ t10) := by
  simp [T11.eval]

private lemma V5.evalCheb_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v : V5 ℤ) (w : R) :
    φ (v.evalCheb w) = v.evalCheb (φ w) := by
  simp [V5.evalCheb, cheb_map]

private lemma V3.dot_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : V3 R) :
    φ (V3.dot a b) = V3.dot (a.map φ) (b.map φ) := by simp [V3.dot, V3.map]

private lemma V4.dot_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : V4 R) :
    φ (V4.dot a b) = V4.dot (a.map φ) (b.map φ) := by simp [V4.dot, V4.map]

private lemma V6.dot_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : V6 R) :
    φ (V6.dot a b) = V6.dot (a.map φ) (b.map φ) := by simp [V6.dot, V6.map]

private lemma V9.dot_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : V9 R) :
    φ (V9.dot a b) = V9.dot (a.map φ) (b.map φ) := by simp [V9.dot, V9.map]

private lemma sumSq1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) (l : List R) :
    φ (sumSq1 u l) = sumSq1 (φ u) (l.map φ) := by
  induction l with
  | nil => simp [sumSq1]
  | cons s rest ih => simp [sumSq1, ih]

private lemma sumSq3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : V3 R) (l : List (V3 R)) :
    φ (sumSq3 u l) = sumSq3 (u.map φ) (l.map (V3.map φ)) := by
  induction l with
  | nil => simp [sumSq3]
  | cons s rest ih => simp [sumSq3, V3.dot_map, ih]

private lemma sumSq4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : V4 R) (l : List (V4 R)) :
    φ (sumSq4 u l) = sumSq4 (u.map φ) (l.map (V4.map φ)) := by
  induction l with
  | nil => simp [sumSq4]
  | cons s rest ih => simp [sumSq4, V4.dot_map, ih]

private lemma sumSq6_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : V6 R) (l : List (V6 R)) :
    φ (sumSq6 u l) = sumSq6 (u.map φ) (l.map (V6.map φ)) := by
  induction l with
  | nil => simp [sumSq6]
  | cons s rest ih => simp [sumSq6, V6.dot_map, ih]

private lemma sumSq9_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : V9 R) (l : List (V9 R)) :
    φ (sumSq9 u l) = sumSq9 (u.map φ) (l.map (V9.map φ)) := by
  induction l with
  | nil => simp [sumSq9]
  | cons s rest ih => simp [sumSq9, V9.dot_map, ih]

private lemma sumSqEdge_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u1 v1 : R) (uv12 uv21 : V6 R) (l : List (V6 R)) :
    φ (sumSqEdge u1 v1 uv12 uv21 l) = sumSqEdge (φ u1) (φ v1) (uv12.map φ) (uv21.map φ) (l.map (V6.map φ)) := by
  induction l with
  | nil => simp [sumSqEdge]
  | cons s rest ih => simp [sumSqEdge, V6.dot_map, ih]

private lemma sumSq1D_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) (l : List (V5 ℤ)) :
    φ (sumSq1D w l) = sumSq1D (φ w) l := by
  induction l with
  | nil => simp [sumSq1D]
  | cons v rest ih => simp [sumSq1D, V5.evalCheb_map, ih]

private lemma sumFac_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p1 p2 : Bool) (w1 w2 : R) (l : List (V5 ℤ × V5 ℤ)) :
    φ (sumFac p1 p2 w1 w2 l) = sumFac p1 p2 (φ w1) (φ w2) l := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih =>
    simp only [sumFac, map_add, map_mul, ih]
    cases p1 <;> cases p2 <;> simp [V5.evalCheb_map]

private lemma evalChebList_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : R) (l : List (ℕ × ℤ)) :
    φ (evalChebList x l) = evalChebList (φ x) l := by
  induction l with
  | nil => simp [evalChebList]
  | cons p rest ih => simp [evalChebList, cheb_map, ih]

-- Nonnegativity of SOS sums over ℝ
private lemma sumSq1_nonneg (u : ℝ) (l : List ℝ) : 0 ≤ sumSq1 u l := by
  induction l with
  | nil => simp [sumSq1]
  | cons s rest ih => simp only [sumSq1]; linarith [mul_self_nonneg (u * s)]

private lemma sumSq3_nonneg (u : V3 ℝ) (l : List (V3 ℝ)) : 0 ≤ sumSq3 u l := by
  induction l with
  | nil => simp [sumSq3]
  | cons s rest ih => simp only [sumSq3]; linarith [mul_self_nonneg (V3.dot u s)]

private lemma sumSq4_nonneg (u : V4 ℝ) (l : List (V4 ℝ)) : 0 ≤ sumSq4 u l := by
  induction l with
  | nil => simp [sumSq4]
  | cons s rest ih => simp only [sumSq4]; linarith [mul_self_nonneg (V4.dot u s)]

private lemma sumSq6_nonneg (u : V6 ℝ) (l : List (V6 ℝ)) : 0 ≤ sumSq6 u l := by
  induction l with
  | nil => simp [sumSq6]
  | cons s rest ih => simp only [sumSq6]; linarith [mul_self_nonneg (V6.dot u s)]

private lemma sumSq9_nonneg (u : V9 ℝ) (l : List (V9 ℝ)) : 0 ≤ sumSq9 u l := by
  induction l with
  | nil => simp [sumSq9]
  | cons s rest ih => simp only [sumSq9]; linarith [mul_self_nonneg (V9.dot u s)]

private lemma sumSqEdge_nonneg {u1 v1 : ℝ} (hu : 0 ≤ u1) (hv : 0 ≤ v1)
    (uv12 uv21 : V6 ℝ) (l : List (V6 ℝ)) : 0 ≤ sumSqEdge u1 v1 uv12 uv21 l := by
  induction l with
  | nil => simp [sumSqEdge]
  | cons s rest ih =>
    simp only [sumSqEdge]
    have h1 : 0 ≤ u1 * (V6.dot uv12 s * V6.dot uv12 s) := mul_nonneg hu (mul_self_nonneg _)
    have h2 : 0 ≤ v1 * (V6.dot uv21 s * V6.dot uv21 s) := mul_nonneg hv (mul_self_nonneg _)
    linarith

private lemma sumSq1D_nonneg (w : ℝ) (l : List (V5 ℤ)) : 0 ≤ sumSq1D w l := by
  induction l with
  | nil => simp [sumSq1D]
  | cons v rest ih => simp only [sumSq1D]; linarith [mul_self_nonneg (v.evalCheb w)]

-- Symmetry helpers
private lemma sumSqEdge_symm {R : Type*} [CommRing R] (u1 v1 : R) (uv12 uv21 : V6 R) (l : List (V6 R)) :
    sumSqEdge v1 u1 uv21 uv12 l = sumSqEdge u1 v1 uv12 uv21 l := by
  induction l with
  | nil => simp [sumSqEdge]
  | cons s rest ih => simp only [sumSqEdge, ih]; ring

private lemma sumSq1_neg {R : Type*} [CommRing R] (u : R) (l : List R) :
    sumSq1 (-u) l = sumSq1 u l := by
  induction l with
  | nil => simp [sumSq1]
  | cons s rest ih => simp only [sumSq1, ih]; ring

private lemma sumSq3_neg {R : Type*} [CommRing R] (a b c : R) (l : List (V3 R)) :
    sumSq3 ⟨-a, -b, -c⟩ l = sumSq3 ⟨a, b, c⟩ l := by
  induction l with
  | nil => simp [sumSq3]
  | cons s rest ih =>
    simp only [sumSq3, V3.dot, ih]
    ring

private lemma sumFac_symm {R : Type*} [CommRing R] (p : Bool) (w1 w2 : R) (l : List (V5 ℤ × V5 ℤ)) :
    sumFac p p w2 w1 l = sumFac p p w1 w2 l := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih => simp only [sumFac, ih]; ring

-- Generic natDegree lemmas over Polynomial ℝ
private lemma natDegree_intCast_mul_le (c : ℤ) (q : Polynomial ℝ) (d : ℕ) (hq : q.natDegree ≤ d) :
    ((c : Polynomial ℝ) * q).natDegree ≤ d := by
  have hc : (c : Polynomial ℝ) = Polynomial.C (c : ℝ) := by simp
  rw [hc]
  exact le_trans (Polynomial.natDegree_C_mul_le (c : ℝ) q) hq

private lemma natDegree_ofNat_mul_le (c : ℕ) {q : Polynomial ℝ} {d : ℕ} (hq : q.natDegree ≤ d) :
    ((c : Polynomial ℝ) * q).natDegree ≤ d := by
  have hc : (c : Polynomial ℝ) = Polynomial.C (c : ℝ) := by simp
  rw [hc]
  exact le_trans (Polynomial.natDegree_C_mul_le (c : ℝ) q) hq

private lemma natDegree_add_le_of {p q : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)

private lemma natDegree_sub_le_of {p q : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p - q).natDegree ≤ d :=
  le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)

private lemma natDegree_mul_le_of {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) : (p * q).natDegree ≤ a + b :=
  le_trans Polynomial.natDegree_mul_le (add_le_add hp hq)

private lemma natDegree_const_mul_le {c q : Polynomial ℝ} {d : ℕ}
    (hc : c.natDegree ≤ 0) (hq : q.natDegree ≤ d) : (c * q).natDegree ≤ d :=
  le_trans (natDegree_mul_le_of hc hq) (by omega)

private lemma T5.natDegree_eval_le (p : T5) {t0 t1 t2 t3 t4 : Polynomial ℝ} {d : ℕ}
    (h0 : t0.natDegree ≤ d) (h1 : t1.natDegree ≤ d) (h2 : t2.natDegree ≤ d)
    (h3 : t3.natDegree ≤ d) (h4 : t4.natDegree ≤ d) :
    (p.eval t0 t1 t2 t3 t4).natDegree ≤ d := by
  unfold T5.eval
  exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_intCast_mul_le _ _ _ h0) (natDegree_intCast_mul_le _ _ _ h1))
    (natDegree_intCast_mul_le _ _ _ h2)) (natDegree_intCast_mul_le _ _ _ h3))
    (natDegree_intCast_mul_le _ _ _ h4)

private lemma T6.natDegree_eval_le (p : T6) {t0 t1 t2 t3 t4 t5 : Polynomial ℝ} {d : ℕ}
    (h0 : t0.natDegree ≤ d) (h1 : t1.natDegree ≤ d) (h2 : t2.natDegree ≤ d)
    (h3 : t3.natDegree ≤ d) (h4 : t4.natDegree ≤ d) (h5 : t5.natDegree ≤ d) :
    (p.eval t0 t1 t2 t3 t4 t5).natDegree ≤ d := by
  unfold T6.eval
  exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_intCast_mul_le _ _ _ h0) (natDegree_intCast_mul_le _ _ _ h1))
    (natDegree_intCast_mul_le _ _ _ h2)) (natDegree_intCast_mul_le _ _ _ h3))
    (natDegree_intCast_mul_le _ _ _ h4)) (natDegree_intCast_mul_le _ _ _ h5)

private lemma T11.natDegree_eval_le (p : T11) {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Polynomial ℝ} {d : ℕ}
    (h0 : t0.natDegree ≤ d) (h1 : t1.natDegree ≤ d) (h2 : t2.natDegree ≤ d)
    (h3 : t3.natDegree ≤ d) (h4 : t4.natDegree ≤ d) (h5 : t5.natDegree ≤ d)
    (h6 : t6.natDegree ≤ d) (h7 : t7.natDegree ≤ d) (h8 : t8.natDegree ≤ d)
    (h9 : t9.natDegree ≤ d) (h10 : t10.natDegree ≤ d) :
    (p.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10).natDegree ≤ d := by
  unfold T11.eval
  exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_intCast_mul_le _ _ _ h0) (natDegree_intCast_mul_le _ _ _ h1))
    (natDegree_intCast_mul_le _ _ _ h2)) (natDegree_intCast_mul_le _ _ _ h3))
    (natDegree_intCast_mul_le _ _ _ h4)) (natDegree_intCast_mul_le _ _ _ h5))
    (natDegree_intCast_mul_le _ _ _ h6)) (natDegree_intCast_mul_le _ _ _ h7))
    (natDegree_intCast_mul_le _ _ _ h8)) (natDegree_intCast_mul_le _ _ _ h9))
    (natDegree_intCast_mul_le _ _ _ h10)

private lemma V5.natDegree_evalCheb_le (v : V5 ℤ) {w : Polynomial ℝ} {d : ℕ} (hw : w.natDegree ≤ d) :
    (v.evalCheb w).natDegree ≤ 4 * d := by
  unfold V5.evalCheb
  exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
    (natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le 0 w d hw) (by omega)))
    (natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le 1 w d hw) (by omega))))
    (natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le 2 w d hw) (by omega))))
    (natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le 3 w d hw) (by omega))))
    (natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le 4 w d hw) (by omega)))

private lemma natDegree_sumSq1_le {u : Polynomial ℝ} {l : List (Polynomial ℝ)} {a b : ℕ}
    (hu : u.natDegree ≤ a) (hl : ∀ s ∈ l, s.natDegree ≤ b) :
    (sumSq1 u l).natDegree ≤ 2 * (a + b) := by
  induction l with
  | nil => simp [sumSq1]
  | cons s rest ih =>
    simp only [sumSq1]
    have hs := hl s (by simp)
    have h1 : (u * s * (u * s)).natDegree ≤ 2 * (a + b) := by
      have h := natDegree_mul_le_of (natDegree_mul_le_of hu hs) (natDegree_mul_le_of hu hs)
      omega
    exact natDegree_add_le_of h1 (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSq3_le {u : V3 (Polynomial ℝ)} {l : List (V3 (Polynomial ℝ))} {a b : ℕ}
    (hu : u.c0.natDegree ≤ a ∧ u.c1.natDegree ≤ a ∧ u.c2.natDegree ≤ a)
    (hl : ∀ s ∈ l, s.c0.natDegree ≤ b ∧ s.c1.natDegree ≤ b ∧ s.c2.natDegree ≤ b) :
    (sumSq3 u l).natDegree ≤ 2 * (a + b) := by
  induction l with
  | nil => simp [sumSq3]
  | cons s rest ih =>
    simp only [sumSq3]
    have hs := hl s (by simp)
    have hd : (V3.dot u s).natDegree ≤ a + b := by
      unfold V3.dot
      exact natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of hu.1 hs.1) (natDegree_mul_le_of hu.2.1 hs.2.1))
        (natDegree_mul_le_of hu.2.2 hs.2.2)
    have h1 : (V3.dot u s * V3.dot u s).natDegree ≤ 2 * (a + b) := by
      have := natDegree_mul_le_of hd hd; omega
    exact natDegree_add_le_of h1 (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSq4_le {u : V4 (Polynomial ℝ)} {l : List (V4 (Polynomial ℝ))} {a b : ℕ}
    (hu : u.c0.natDegree ≤ a ∧ u.c1.natDegree ≤ a ∧ u.c2.natDegree ≤ a ∧ u.c3.natDegree ≤ a)
    (hl : ∀ s ∈ l, s.c0.natDegree ≤ b ∧ s.c1.natDegree ≤ b ∧ s.c2.natDegree ≤ b ∧ s.c3.natDegree ≤ b) :
    (sumSq4 u l).natDegree ≤ 2 * (a + b) := by
  induction l with
  | nil => simp [sumSq4]
  | cons s rest ih =>
    simp only [sumSq4]
    have hs := hl s (by simp)
    have hd : (V4.dot u s).natDegree ≤ a + b := by
      unfold V4.dot
      exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of hu.1 hs.1) (natDegree_mul_le_of hu.2.1 hs.2.1))
        (natDegree_mul_le_of hu.2.2.1 hs.2.2.1)) (natDegree_mul_le_of hu.2.2.2 hs.2.2.2)
    have h1 : (V4.dot u s * V4.dot u s).natDegree ≤ 2 * (a + b) := by
      have := natDegree_mul_le_of hd hd; omega
    exact natDegree_add_le_of h1 (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSq6_le {u : V6 (Polynomial ℝ)} {l : List (V6 (Polynomial ℝ))} {a b : ℕ}
    (hu : u.c0.natDegree ≤ a ∧ u.c1.natDegree ≤ a ∧ u.c2.natDegree ≤ a ∧
          u.c3.natDegree ≤ a ∧ u.c4.natDegree ≤ a ∧ u.c5.natDegree ≤ a)
    (hl : ∀ s ∈ l, s.c0.natDegree ≤ b ∧ s.c1.natDegree ≤ b ∧ s.c2.natDegree ≤ b ∧
          s.c3.natDegree ≤ b ∧ s.c4.natDegree ≤ b ∧ s.c5.natDegree ≤ b) :
    (sumSq6 u l).natDegree ≤ 2 * (a + b) := by
  induction l with
  | nil => simp [sumSq6]
  | cons s rest ih =>
    simp only [sumSq6]
    have hs := hl s (by simp)
    have hd : (V6.dot u s).natDegree ≤ a + b := by
      unfold V6.dot
      exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of hu.1 hs.1) (natDegree_mul_le_of hu.2.1 hs.2.1))
        (natDegree_mul_le_of hu.2.2.1 hs.2.2.1)) (natDegree_mul_le_of hu.2.2.2.1 hs.2.2.2.1))
        (natDegree_mul_le_of hu.2.2.2.2.1 hs.2.2.2.2.1)) (natDegree_mul_le_of hu.2.2.2.2.2 hs.2.2.2.2.2)
    have h1 : (V6.dot u s * V6.dot u s).natDegree ≤ 2 * (a + b) := by
      have := natDegree_mul_le_of hd hd; omega
    exact natDegree_add_le_of h1 (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSq9_le {u : V9 (Polynomial ℝ)} {l : List (V9 (Polynomial ℝ))} {a b : ℕ}
    (hu : u.c0.natDegree ≤ a ∧ u.c1.natDegree ≤ a ∧ u.c2.natDegree ≤ a ∧
          u.c3.natDegree ≤ a ∧ u.c4.natDegree ≤ a ∧ u.c5.natDegree ≤ a ∧
          u.c6.natDegree ≤ a ∧ u.c7.natDegree ≤ a ∧ u.c8.natDegree ≤ a)
    (hl : ∀ s ∈ l, s.c0.natDegree ≤ b ∧ s.c1.natDegree ≤ b ∧ s.c2.natDegree ≤ b ∧
          s.c3.natDegree ≤ b ∧ s.c4.natDegree ≤ b ∧ s.c5.natDegree ≤ b ∧
          s.c6.natDegree ≤ b ∧ s.c7.natDegree ≤ b ∧ s.c8.natDegree ≤ b) :
    (sumSq9 u l).natDegree ≤ 2 * (a + b) := by
  induction l with
  | nil => simp [sumSq9]
  | cons s rest ih =>
    simp only [sumSq9]
    have hs := hl s (by simp)
    have hd : (V9.dot u s).natDegree ≤ a + b := by
      unfold V9.dot
      exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of hu.1 hs.1) (natDegree_mul_le_of hu.2.1 hs.2.1))
        (natDegree_mul_le_of hu.2.2.1 hs.2.2.1)) (natDegree_mul_le_of hu.2.2.2.1 hs.2.2.2.1))
        (natDegree_mul_le_of hu.2.2.2.2.1 hs.2.2.2.2.1)) (natDegree_mul_le_of hu.2.2.2.2.2.1 hs.2.2.2.2.2.1))
        (natDegree_mul_le_of hu.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.1))
        (natDegree_mul_le_of hu.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1))
        (natDegree_mul_le_of hu.2.2.2.2.2.2.2.2 hs.2.2.2.2.2.2.2.2)
    have h1 : (V9.dot u s * V9.dot u s).natDegree ≤ 2 * (a + b) := by
      have := natDegree_mul_le_of hd hd; omega
    exact natDegree_add_le_of h1 (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSqEdge_le {u1 v1 : Polynomial ℝ} {uv12 uv21 : V6 (Polynomial ℝ)}
    {l : List (V6 (Polynomial ℝ))} {du1 dv1 a1 a2 b d : ℕ}
    (hu1 : u1.natDegree ≤ du1) (hv1 : v1.natDegree ≤ dv1)
    (huv12 : uv12.c0.natDegree ≤ a1 ∧ uv12.c1.natDegree ≤ a1 ∧ uv12.c2.natDegree ≤ a1 ∧
             uv12.c3.natDegree ≤ a1 ∧ uv12.c4.natDegree ≤ a1 ∧ uv12.c5.natDegree ≤ a1)
    (huv21 : uv21.c0.natDegree ≤ a2 ∧ uv21.c1.natDegree ≤ a2 ∧ uv21.c2.natDegree ≤ a2 ∧
             uv21.c3.natDegree ≤ a2 ∧ uv21.c4.natDegree ≤ a2 ∧ uv21.c5.natDegree ≤ a2)
    (hl : ∀ s ∈ l, s.c0.natDegree ≤ b ∧ s.c1.natDegree ≤ b ∧ s.c2.natDegree ≤ b ∧
          s.c3.natDegree ≤ b ∧ s.c4.natDegree ≤ b ∧ s.c5.natDegree ≤ b)
    (hd1 : du1 + 2 * (a1 + b) ≤ d) (hd2 : dv1 + 2 * (a2 + b) ≤ d) :
    (sumSqEdge u1 v1 uv12 uv21 l).natDegree ≤ d := by
  induction l with
  | nil => simp [sumSqEdge]
  | cons s rest ih =>
    simp only [sumSqEdge]
    have hs := hl s (by simp)
    have hp1 : (V6.dot uv12 s).natDegree ≤ a1 + b := by
      unfold V6.dot
      exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of huv12.1 hs.1) (natDegree_mul_le_of huv12.2.1 hs.2.1))
        (natDegree_mul_le_of huv12.2.2.1 hs.2.2.1)) (natDegree_mul_le_of huv12.2.2.2.1 hs.2.2.2.1))
        (natDegree_mul_le_of huv12.2.2.2.2.1 hs.2.2.2.2.1)) (natDegree_mul_le_of huv12.2.2.2.2.2 hs.2.2.2.2.2)
    have hp2 : (V6.dot uv21 s).natDegree ≤ a2 + b := by
      unfold V6.dot
      exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
        (natDegree_mul_le_of huv21.1 hs.1) (natDegree_mul_le_of huv21.2.1 hs.2.1))
        (natDegree_mul_le_of huv21.2.2.1 hs.2.2.1)) (natDegree_mul_le_of huv21.2.2.2.1 hs.2.2.2.1))
        (natDegree_mul_le_of huv21.2.2.2.2.1 hs.2.2.2.2.1)) (natDegree_mul_le_of huv21.2.2.2.2.2 hs.2.2.2.2.2)
    have ht1 : (u1 * (V6.dot uv12 s * V6.dot uv12 s)).natDegree ≤ d := by
      have := natDegree_mul_le_of hu1 (natDegree_mul_le_of hp1 hp1); omega
    have ht2 : (v1 * (V6.dot uv21 s * V6.dot uv21 s)).natDegree ≤ d := by
      have := natDegree_mul_le_of hv1 (natDegree_mul_le_of hp2 hp2); omega
    exact natDegree_add_le_of (natDegree_add_le_of ht1 ht2) (ih fun x hx => hl x (by simp [hx]))

private lemma natDegree_sumSq1D_le {w : Polynomial ℝ} {l : List (V5 ℤ)} {d : ℕ} (hw : w.natDegree ≤ d) :
    (sumSq1D w l).natDegree ≤ 8 * d := by
  induction l with
  | nil => simp [sumSq1D]
  | cons v rest ih =>
    simp only [sumSq1D]
    have h1 := natDegree_mul_le_of (V5.natDegree_evalCheb_le v hw) (V5.natDegree_evalCheb_le v hw)
    exact natDegree_add_le_of (by omega) ih

private lemma natDegree_sumFac_le (p1 p2 : Bool) {w1 w2 : Polynomial ℝ} {d1 d2 : ℕ}
    (h1 : w1.natDegree ≤ d1) (h2 : w2.natDegree ≤ d2) (l : List (V5 ℤ × V5 ℤ)) :
    (sumFac p1 p2 w1 w2 l).natDegree ≤ 4 * d1 + 4 * d2 := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih =>
    simp only [sumFac]
    have ha : (if p1 then pair.2.evalCheb w1 else pair.1.evalCheb w1).natDegree ≤ 4 * d1 := by
      cases p1 <;> exact V5.natDegree_evalCheb_le _ h1
    have hb : (if p2 then pair.2.evalCheb w2 else pair.1.evalCheb w2).natDegree ≤ 4 * d2 := by
      cases p2 <;> exact V5.natDegree_evalCheb_le _ h2
    exact natDegree_add_le_of (natDegree_mul_le_of ha hb) ih

private lemma natDegree_evalChebList_le {x : Polynomial ℝ} {l : List (ℕ × ℤ)} {dx maxn : ℕ}
    (hx : x.natDegree ≤ dx) (hl : ∀ p ∈ l, p.1 ≤ maxn) :
    (evalChebList x l).natDegree ≤ maxn * dx := by
  induction l with
  | nil => simp [evalChebList]
  | cons p rest ih =>
    simp only [evalChebList]
    have hp := hl p (by simp)
    have h1 : ((p.2 : Polynomial ℝ) * cheb p.1 x).natDegree ≤ maxn * dx :=
      natDegree_intCast_mul_le _ _ _ (le_trans (natDegree_cheb_le p.1 x dx hx) (Nat.mul_le_mul_right dx hp))
    exact natDegree_add_le_of h1 (ih fun q hq => hl q (by simp [hq]))

-- Contraction helpers for T5/T6 blocks
private def cV3_5 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 : R) (m : V3 T5) : V3 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4, m.c1.eval t0 t1 t2 t3 t4, m.c2.eval t0 t1 t2 t3 t4⟩

private def cV3_6 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 t5 : R) (m : V3 T6) : V3 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4 t5, m.c1.eval t0 t1 t2 t3 t4 t5, m.c2.eval t0 t1 t2 t3 t4 t5⟩

private def cV4_5 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 : R) (m : V4 T5) : V4 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4, m.c1.eval t0 t1 t2 t3 t4, m.c2.eval t0 t1 t2 t3 t4, m.c3.eval t0 t1 t2 t3 t4⟩

private def cV4_6 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 t5 : R) (m : V4 T6) : V4 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4 t5, m.c1.eval t0 t1 t2 t3 t4 t5, m.c2.eval t0 t1 t2 t3 t4 t5, m.c3.eval t0 t1 t2 t3 t4 t5⟩

private def cV6_5 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 : R) (m : V6 T5) : V6 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4, m.c1.eval t0 t1 t2 t3 t4, m.c2.eval t0 t1 t2 t3 t4,
   m.c3.eval t0 t1 t2 t3 t4, m.c4.eval t0 t1 t2 t3 t4, m.c5.eval t0 t1 t2 t3 t4⟩

private def cV6_6 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 t5 : R) (m : V6 T6) : V6 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4 t5, m.c1.eval t0 t1 t2 t3 t4 t5, m.c2.eval t0 t1 t2 t3 t4 t5,
   m.c3.eval t0 t1 t2 t3 t4 t5, m.c4.eval t0 t1 t2 t3 t4 t5, m.c5.eval t0 t1 t2 t3 t4 t5⟩

private def cV9_5 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 : R) (m : V9 T5) : V9 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4, m.c1.eval t0 t1 t2 t3 t4, m.c2.eval t0 t1 t2 t3 t4,
   m.c3.eval t0 t1 t2 t3 t4, m.c4.eval t0 t1 t2 t3 t4, m.c5.eval t0 t1 t2 t3 t4,
   m.c6.eval t0 t1 t2 t3 t4, m.c7.eval t0 t1 t2 t3 t4, m.c8.eval t0 t1 t2 t3 t4⟩

private def cV9_6 {R : Type*} [CommRing R] (t0 t1 t2 t3 t4 t5 : R) (m : V9 T6) : V9 R :=
  ⟨m.c0.eval t0 t1 t2 t3 t4 t5, m.c1.eval t0 t1 t2 t3 t4 t5, m.c2.eval t0 t1 t2 t3 t4 t5,
   m.c3.eval t0 t1 t2 t3 t4 t5, m.c4.eval t0 t1 t2 t3 t4 t5, m.c5.eval t0 t1 t2 t3 t4 t5,
   m.c6.eval t0 t1 t2 t3 t4 t5, m.c7.eval t0 t1 t2 t3 t4 t5, m.c8.eval t0 t1 t2 t3 t4 t5⟩

-- L1 bound lemmas for 1D and 3D Chebyshev remainders
private lemma evalChebList_ge_zero (c0 : ℤ) (l : List (ℕ × ℤ)) (x : ℝ)
    (hlo : -1 ≤ x) (hhi : x ≤ 1)
    (h : (l.map fun p => (Int.natAbs p.2 : ℤ)).sum ≤ c0) :
    0 ≤ (c0 : ℝ) + evalChebList x l := by
  have hle : ∀ ls : List (ℕ × ℤ),
      -(((ls.map fun p => (Int.natAbs p.2 : ℤ)).sum : ℤ) : ℝ) ≤ evalChebList x ls := by
    intro ls
    induction ls with
    | nil => simp [evalChebList]
    | cons p ps ih =>
      simp only [evalChebList, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_natCast]
      have habs : |(p.2 : ℝ) * cheb p.1 x| ≤ |(p.2 : ℝ)| := by
        rw [abs_mul]
        calc |(p.2 : ℝ)| * |cheb p.1 x| ≤ |(p.2 : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left (abs_cheb_le_one p.1 hlo hhi) (abs_nonneg _)
          _ = |(p.2 : ℝ)| := mul_one _
      have hnat : |(p.2 : ℝ)| = (Int.natAbs p.2 : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      have hlow : -((Int.natAbs p.2 : ℝ)) ≤ (p.2 : ℝ) * cheb p.1 x := by
        have := neg_abs_le ((p.2 : ℝ) * cheb p.1 x); linarith
      linarith
  have hreal : (((l.map fun p => (Int.natAbs p.2 : ℤ)).sum : ℤ) : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast h
  linarith [hle l]

private lemma T11.eval_abs_le (p : T11) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |p.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
            (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t)| ≤ (p.natAbsSum : ℝ) := by
  have hb : ∀ (n : ℕ) (c : ℤ), |(c : ℝ) * cheb n t| ≤ (Int.natAbs c : ℝ) := by
    intro n c
    rw [abs_mul]
    have hnat : |(c : ℝ)| = (Int.natAbs c : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hnat]
    calc (Int.natAbs c : ℝ) * |cheb n t| ≤ (Int.natAbs c : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (abs_cheb_le_one n ht1 ht2) (Nat.cast_nonneg _)
      _ = (Int.natAbs c : ℝ) := mul_one _
  unfold T11.eval T11.natAbsSum
  simp only [Int.cast_add, Int.cast_natCast]
  have h0 := hb 0 p.a0; have h1 := hb 1 p.a1; have h2 := hb 2 p.a2; have h3 := hb 3 p.a3
  have h4 := hb 4 p.a4; have h5 := hb 5 p.a5; have h6 := hb 6 p.a6; have h7 := hb 7 p.a7
  have h8 := hb 8 p.a8; have h9 := hb 9 p.a9; have h10 := hb 10 p.a10
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t + (p.a5 : ℝ) * cheb 5 t +
    (p.a6 : ℝ) * cheb 6 t + (p.a7 : ℝ) * cheb 7 t + (p.a8 : ℝ) * cheb 8 t +
    (p.a9 : ℝ) * cheb 9 t) ((p.a10 : ℝ) * cheb 10 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t + (p.a5 : ℝ) * cheb 5 t +
    (p.a6 : ℝ) * cheb 6 t + (p.a7 : ℝ) * cheb 7 t + (p.a8 : ℝ) * cheb 8 t) ((p.a9 : ℝ) * cheb 9 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t + (p.a5 : ℝ) * cheb 5 t +
    (p.a6 : ℝ) * cheb 6 t + (p.a7 : ℝ) * cheb 7 t) ((p.a8 : ℝ) * cheb 8 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t + (p.a5 : ℝ) * cheb 5 t +
    (p.a6 : ℝ) * cheb 6 t) ((p.a7 : ℝ) * cheb 7 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t + (p.a5 : ℝ) * cheb 5 t) ((p.a6 : ℝ) * cheb 6 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t + (p.a4 : ℝ) * cheb 4 t) ((p.a5 : ℝ) * cheb 5 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t +
    (p.a3 : ℝ) * cheb 3 t) ((p.a4 : ℝ) * cheb 4 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t + (p.a2 : ℝ) * cheb 2 t) ((p.a3 : ℝ) * cheb 3 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t + (p.a1 : ℝ) * cheb 1 t) ((p.a2 : ℝ) * cheb 2 t)
  have := abs_add_le ((p.a0 : ℝ) * cheb 0 t) ((p.a1 : ℝ) * cheb 1 t)
  linarith

private lemma T11.eval_le_a0_add_tail (p : T11) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    p.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
           (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t) ≤
      (p.a0 : ℝ) + (p.natAbsTail : ℝ) := by
  have hb : ∀ (n : ℕ) (c : ℤ), (c : ℝ) * cheb n t ≤ (Int.natAbs c : ℝ) := by
    intro n c
    have hnat : |(c : ℝ)| = (Int.natAbs c : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    calc (c : ℝ) * cheb n t ≤ |(c : ℝ) * cheb n t| := le_abs_self _
      _ = |(c : ℝ)| * |cheb n t| := abs_mul _ _
      _ ≤ (Int.natAbs c : ℝ) * 1 := by rw [hnat]; exact mul_le_mul_of_nonneg_left (abs_cheb_le_one n ht1 ht2) (Nat.cast_nonneg _)
      _ = (Int.natAbs c : ℝ) := mul_one _
  unfold T11.eval T11.natAbsTail
  have hc0 : cheb 0 t = 1 := rfl
  rw [hc0, mul_one]
  simp only [Int.cast_add, Int.cast_natCast]
  linarith [hb 1 p.a1, hb 2 p.a2, hb 3 p.a3, hb 4 p.a4, hb 5 p.a5,
            hb 6 p.a6, hb 7 p.a7, hb 8 p.a8, hb 9 p.a9, hb 10 p.a10]

private def pick5 {α : Type*} (x0 x1 x2 x3 x4 : α) : ℕ → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => x4

private lemma pick5_map {α β : Type*} (f : α → β) (x0 x1 x2 x3 x4 : α) (k : ℕ) :
    f (pick5 x0 x1 x2 x3 x4 k) = pick5 (f x0) (f x1) (f x2) (f x3) (f x4) k := by
  rcases k with _ | _ | _ | _ | _ <;> rfl

private def evalHRestSym {R : Type*} [CommRing R] (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : R) :
    List (ℕ × ℕ × R) → R
  | [] => 0
  | (i, j, c) :: rest =>
    (if i = j then c * (pick5 u0 u1 u2 u3 u4 i * pick5 v0 v1 v2 v3 v4 i)
     else c * (pick5 u0 u1 u2 u3 u4 i * pick5 v0 v1 v2 v3 v4 j +
               pick5 u0 u1 u2 u3 u4 j * pick5 v0 v1 v2 v3 v4 i)) +
    evalHRestSym u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 rest

private def evalHRestNS {R : Type*} [CommRing R] (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : R) :
    List (ℕ × ℕ × R) → R
  | [] => 0
  | (i, j, c) :: rest =>
    c * (pick5 u0 u1 u2 u3 u4 i * pick5 v0 v1 v2 v3 v4 j) +
    evalHRestNS u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 rest

private lemma evalHRestSym_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : R) (l : List (ℕ × ℕ × R)) :
    φ (evalHRestSym u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 l) =
      evalHRestSym (φ u0) (φ u1) (φ u2) (φ u3) (φ u4) (φ v0) (φ v1) (φ v2) (φ v3) (φ v4)
        (l.map fun e => (e.1, e.2.1, φ e.2.2)) := by
  induction l with
  | nil => simp [evalHRestSym]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    simp only [evalHRestSym, List.map_cons, map_add, ih]
    congr 1
    split_ifs <;> simp only [map_mul, map_add, pick5_map φ]

private lemma evalHRestNS_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : R) (l : List (ℕ × ℕ × R)) :
    φ (evalHRestNS u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 l) =
      evalHRestNS (φ u0) (φ u1) (φ u2) (φ u3) (φ u4) (φ v0) (φ v1) (φ v2) (φ v3) (φ v4)
        (l.map fun e => (e.1, e.2.1, φ e.2.2)) := by
  induction l with
  | nil => simp [evalHRestNS]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    simp only [evalHRestNS, List.map_cons, map_add, ih, map_mul, pick5_map]

private lemma evalHRestSym_symm {R : Type*} [CommRing R]
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : R) (l : List (ℕ × ℕ × R)) :
    evalHRestSym v0 v1 v2 v3 v4 u0 u1 u2 u3 u4 l =
      evalHRestSym u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 l := by
  induction l with
  | nil => simp [evalHRestSym]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    simp only [evalHRestSym, ih]
    congr 1
    split_ifs <;> ring

private lemma natDegree_evalHRestSym_le
    {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : Polynomial ℝ} {l : List (ℕ × ℕ × Polynomial ℝ)} {du dv dc : ℕ}
    (hu : u0.natDegree ≤ du ∧ u1.natDegree ≤ du ∧ u2.natDegree ≤ du ∧ u3.natDegree ≤ du ∧ u4.natDegree ≤ du)
    (hv : v0.natDegree ≤ dv ∧ v1.natDegree ≤ dv ∧ v2.natDegree ≤ dv ∧ v3.natDegree ≤ dv ∧ v4.natDegree ≤ dv)
    (hl : ∀ e ∈ l, e.2.2.natDegree ≤ dc) :
    (evalHRestSym u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 l).natDegree ≤ dc + du + dv := by
  have pickU : ∀ k, (pick5 u0 u1 u2 u3 u4 k).natDegree ≤ du := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> simp [pick5, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
  have pickV : ∀ k, (pick5 v0 v1 v2 v3 v4 k).natDegree ≤ dv := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> simp [pick5, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  induction l with
  | nil => simp [evalHRestSym]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    simp only [evalHRestSym]
    have hc := hl (i, j, c) (by simp)
    refine natDegree_add_le_of ?_ (ih fun x hx => hl x (by simp [hx]))
    split_ifs
    · exact le_trans (natDegree_mul_le_of hc (natDegree_mul_le_of (pickU i) (pickV i))) (by omega)
    · exact le_trans (natDegree_mul_le_of hc (natDegree_add_le_of
        (natDegree_mul_le_of (pickU i) (pickV j)) (natDegree_mul_le_of (pickU j) (pickV i)))) (by omega)

private lemma natDegree_evalHRestNS_le
    {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : Polynomial ℝ} {l : List (ℕ × ℕ × Polynomial ℝ)} {du dv dc : ℕ}
    (hu : u0.natDegree ≤ du ∧ u1.natDegree ≤ du ∧ u2.natDegree ≤ du ∧ u3.natDegree ≤ du ∧ u4.natDegree ≤ du)
    (hv : v0.natDegree ≤ dv ∧ v1.natDegree ≤ dv ∧ v2.natDegree ≤ dv ∧ v3.natDegree ≤ dv ∧ v4.natDegree ≤ dv)
    (hl : ∀ e ∈ l, e.2.2.natDegree ≤ dc) :
    (evalHRestNS u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 l).natDegree ≤ dc + du + dv := by
  have pickU : ∀ k, (pick5 u0 u1 u2 u3 u4 k).natDegree ≤ du := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> simp [pick5, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
  have pickV : ∀ k, (pick5 v0 v1 v2 v3 v4 k).natDegree ≤ dv := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> simp [pick5, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
  induction l with
  | nil => simp [evalHRestNS]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    simp only [evalHRestNS]
    have hc := hl (i, j, c) (by simp)
    exact natDegree_add_le_of
      (le_trans (natDegree_mul_le_of hc (natDegree_mul_le_of (pickU i) (pickV j))) (by omega))
      (ih fun x hx => hl x (by simp [hx]))

private lemma evalH_sym_le_zero (p00 : T11) (rest : List (ℕ × ℕ × T11)) (t w1 w2 : ℝ)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1)
    (h : p00.a0 + p00.natAbsTail +
      (rest.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum ≤ 0) :
    p00.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
             (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t) +
    evalHRestSym (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2)
                 (rest.map fun e => (e.1, e.2.1, e.2.2.eval (cheb 0 t) (cheb 1 t) (cheb 2 t)
                   (cheb 3 t) (cheb 4 t) (cheb 5 t) (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t))) ≤ 0 := by
  have pickU : ∀ k, |pick5 (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1) k| ≤ 1 := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> exact abs_cheb_le_one _ hw1a hw1b
  have pickV : ∀ k, |pick5 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) k| ≤ 1 := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> exact abs_cheb_le_one _ hw2a hw2b
  have hrest : ∀ ls : List (ℕ × ℕ × T11),
      evalHRestSym (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                   (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2)
                   (ls.map fun e => (e.1, e.2.1, e.2.2.eval (cheb 0 t) (cheb 1 t) (cheb 2 t)
                     (cheb 3 t) (cheb 4 t) (cheb 5 t) (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t))) ≤
      (((ls.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum : ℤ) : ℝ) := by
    intro ls
    induction ls with
    | nil => simp [evalHRestSym]
    | cons e ps ih =>
      rcases e with ⟨i, j, p⟩
      simp only [List.map_cons, evalHRestSym, List.sum_cons, Int.cast_add]
      have hp := T11.eval_abs_le p ht1 ht2
      set c := p.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
                      (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t)
      set u_i := pick5 (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1) i
      set u_j := pick5 (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1) j
      set v_i := pick5 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) i
      set v_j := pick5 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) j
      have hterm : (if i = j then c * (u_i * v_i) else c * (u_i * v_j + u_j * v_i)) ≤
          (((if i = j then (1 : ℤ) else 2) * p.natAbsSum : ℤ) : ℝ) := by
        split_ifs
        · simp only [Int.cast_mul, Int.cast_one]
          have h1 : |u_i * v_i| ≤ 1 := by rw [abs_mul]; nlinarith [pickU i, pickV i, abs_nonneg u_i, abs_nonneg v_i]
          calc c * (u_i * v_i) ≤ |c * (u_i * v_i)| := le_abs_self _
            _ = |c| * |u_i * v_i| := abs_mul _ _
            _ ≤ (p.natAbsSum : ℝ) * 1 := mul_le_mul hp h1 (abs_nonneg _) (le_trans (abs_nonneg c) hp)
            _ = 1 * (p.natAbsSum : ℝ) := by ring
        · simp only [Int.cast_mul, Int.cast_ofNat]
          have h1 : |u_i * v_j| ≤ 1 := by rw [abs_mul]; nlinarith [pickU i, pickV j, abs_nonneg u_i, abs_nonneg v_j]
          have h2 : |u_j * v_i| ≤ 1 := by rw [abs_mul]; nlinarith [pickU j, pickV i, abs_nonneg u_j, abs_nonneg v_i]
          have hsum : |u_i * v_j + u_j * v_i| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
          calc c * (u_i * v_j + u_j * v_i) ≤ |c * (u_i * v_j + u_j * v_i)| := le_abs_self _
            _ = |c| * |u_i * v_j + u_j * v_i| := abs_mul _ _
            _ ≤ (p.natAbsSum : ℝ) * 2 := mul_le_mul hp hsum (abs_nonneg _) (le_trans (abs_nonneg c) hp)
            _ = 2 * (p.natAbsSum : ℝ) := by ring
      linarith
  have hreal : (p00.a0 : ℝ) + (p00.natAbsTail : ℝ) +
      (((rest.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast h
  linarith [T11.eval_le_a0_add_tail p00 ht1 ht2, hrest rest]

private lemma evalH_ns_le_zero (p00 : T11) (rest : List (ℕ × ℕ × T11)) (t w1 w2 : ℝ)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1)
    (h : p00.a0 + p00.natAbsTail + (rest.map fun e => e.2.2.natAbsSum).sum ≤ 0) :
    p00.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
             (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t) +
    evalHRestNS (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2)
                (rest.map fun e => (e.1, e.2.1, e.2.2.eval (cheb 0 t) (cheb 1 t) (cheb 2 t)
                  (cheb 3 t) (cheb 4 t) (cheb 5 t) (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t))) ≤ 0 := by
  have pickU : ∀ k, |pick5 (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1) k| ≤ 1 := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> exact abs_cheb_le_one _ hw1a hw1b
  have pickV : ∀ k, |pick5 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) k| ≤ 1 := by
    intro k; rcases k with _ | _ | _ | _ | _ <;> exact abs_cheb_le_one _ hw2a hw2b
  have hrest : ∀ ls : List (ℕ × ℕ × T11),
      evalHRestNS (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                  (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2)
                  (ls.map fun e => (e.1, e.2.1, e.2.2.eval (cheb 0 t) (cheb 1 t) (cheb 2 t)
                    (cheb 3 t) (cheb 4 t) (cheb 5 t) (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t))) ≤
      (((ls.map fun e => e.2.2.natAbsSum).sum : ℤ) : ℝ) := by
    intro ls
    induction ls with
    | nil => simp [evalHRestNS]
    | cons e ps ih =>
      rcases e with ⟨i, j, p⟩
      simp only [List.map_cons, evalHRestNS, List.sum_cons, Int.cast_add]
      have hp := T11.eval_abs_le p ht1 ht2
      set c := p.eval (cheb 0 t) (cheb 1 t) (cheb 2 t) (cheb 3 t) (cheb 4 t) (cheb 5 t)
                      (cheb 6 t) (cheb 7 t) (cheb 8 t) (cheb 9 t) (cheb 10 t)
      set u_i := pick5 (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1) i
      set v_j := pick5 (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) j
      have h1 : |u_i * v_j| ≤ 1 := by rw [abs_mul]; nlinarith [pickU i, pickV j, abs_nonneg u_i, abs_nonneg v_j]
      have hterm : c * (u_i * v_j) ≤ (p.natAbsSum : ℝ) := by
        calc c * (u_i * v_j) ≤ |c * (u_i * v_j)| := le_abs_self _
          _ = |c| * |u_i * v_j| := abs_mul _ _
          _ ≤ (p.natAbsSum : ℝ) * 1 := mul_le_mul hp h1 (abs_nonneg _) (le_trans (abs_nonneg c) hp)
          _ = (p.natAbsSum : ℝ) := mul_one _
      linarith
  have hreal : (p00.a0 : ℝ) + (p00.natAbsTail : ℝ) +
      (((rest.map fun e => e.2.2.natAbsSum).sum : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
  linarith [T11.eval_le_a0_add_tail p00 ht1 ht2, hrest rest]

-- ============================================================================
-- Section 6: Exact rational certificate data (B = 6663/500 = 13.326, D = 10^7)
-- ============================================================================


private def beta0 : V5 ℤ := ⟨4885807, 4971084, 205995, -77749, 14913⟩
private def beta1 : V5 ℤ := ⟨15163071, 5054435, -152926, -55343, -9187⟩

private def A_fac_0 : List (V5 ℤ × V5 ℤ) := [
  (⟨135, -140, -36, -68, 138⟩, ⟨-16, 53, -97, -8, 42⟩),
  (⟨-21, 102, -1, -435, -185⟩, ⟨-13, -53, -57, -273, 194⟩),
  (⟨359, -115, -104, 10, -188⟩, ⟨-80, 26, 507, 16, 115⟩),
  (⟨-8969, -7237, -285, -816, -322⟩, ⟨-12088, 6648, 3001, -3728, -2633⟩),
  (⟨10325, -6727, -5744, 14791, -8753⟩, ⟨15235, 4638, -4279, -40077, -25944⟩),
  (⟨-76706, 36057, 21625, -79151, 24393⟩, ⟨244051, 366955, 90104, 45634, 25527⟩)
]
private def A_fac_1 : List (V5 ℤ × V5 ℤ) := [
  (⟨30, -10, 64, -16, 31⟩, ⟨-11, 12, -1, -36, 62⟩),
  (⟨135, 31, 5, -160, -125⟩, ⟨-104, 144, -190, 126, -19⟩),
  (⟨6, 40, 447, -3, -296⟩, ⟨107, -452, -345, -305, -383⟩),
  (⟨1590, 6505, -22678, -10457, 19568⟩, ⟨-1548, -5312, -19700, -21162, -371⟩),
  (⟨11435, -10410, 3121, -31376, 1466⟩, ⟨-8525, 28817, 41196, -32993, -45291⟩),
  (⟨35070, -122840, -30593, 122296, -39900⟩, ⟨5278, 80090, -58290, -65793, -6160⟩),
  (⟨-433760, 21402, 123921, -66729, 31813⟩, ⟨69939, 252283, -137322, -36866, -9336⟩),
  (⟨2320415, 2203419, 32919, -30229, 8521⟩, ⟨6539622, 1903121, -108092, -16369, -3448⟩)
]
private def A_fac_2 : List (V5 ℤ × V5 ℤ) := [
  (⟨-27, -54, 5, -44, 79⟩, ⟨33, -9, -14, 7, -74⟩),
  (⟨-6, 36, -31, 66, 112⟩, ⟨-17, 30, -22, -45, 44⟩),
  (⟨-27, -66, 91, 103, 18⟩, ⟨46, -45, -13, 99, 60⟩),
  (⟨127, 123, 77, 65, -3⟩, ⟨-137, 173, -222, 208, -192⟩),
  (⟨62, 316, -116, -242, 156⟩, ⟨-58, -512, -154, 250, 142⟩),
  (⟨-67359, 49285, 99519, 29260, -47285⟩, ⟨22539, -70357, -123212, -132362, -42667⟩),
  (⟨-256403, 177661, 110408, -105214, 21497⟩, ⟨23483, 134225, 88571, 84075, 46029⟩),
  (⟨-2879960, -2476245, 100696, 36164, -9644⟩, ⟨-6638412, -1222654, 169569, -7937, 932⟩)
]
private def A_fac_3 : List (V5 ℤ × V5 ℤ) := [
  (⟨16, 48, -62, 55, -35⟩, ⟨-33, 23, 3, -30, 34⟩),
  (⟨-17, 93, 65, -83, -1⟩, ⟨-26, 16, 15, -38, 58⟩),
  (⟨-7, -44, 52, 40, 0⟩, ⟨20, 51, -126, 27, 113⟩),
  (⟨-121, -130, -8, 69, 41⟩, ⟨135, -150, 179, -192, 210⟩),
  (⟨22, 137, -113, -9, 125⟩, ⟨-74, -340, -7, 334, 188⟩),
  (⟨574, -422, 610, 133, -1067⟩, ⟨-82, 456, 1211, 950, 473⟩),
  (⟨37724, -7704, 29120, 3433, -47412⟩, ⟨-16803, -59182, -28325, -30834, -9608⟩),
  (⟨3020017, 2210661, -295792, -14099, 7766⟩, ⟨5235371, 81565, -197866, 21994, -623⟩)
]
private def A_fac_4 : List (V5 ℤ × V5 ℤ) := [
  (⟨-50, 69, -51, 69, -27⟩, ⟨3, 14, -27, -2, 16⟩),
  (⟨-86, -32, 78, 8, -8⟩, ⟨93, -29, -69, 77, -29⟩),
  (⟨-22, -12, 7, -15, 13⟩, ⟨47, 65, -68, -166, -108⟩),
  (⟨-153, -133, -35, 61, 89⟩, ⟨158, -162, 165, -206, 232⟩),
  (⟨-218, 208, -165, -293, 301⟩, ⟨120, 148, 215, 130, -104⟩),
  (⟨-23042, 52127, -36476, -60149, 60664⟩, ⟨-79662, -188440, -94043, -28153, -33616⟩),
  (⟨-2643922, -1555042, 461014, -17165, -1631⟩, ⟨-2940612, 980536, 148322, -20605, 2769⟩)
]
private def A_fac_5 : List (V5 ℤ × V5 ℤ) := [
  (⟨-3, -8, -33, -31, 64⟩, ⟨29, 15, -58, 7, 64⟩),
  (⟨-44, 82, -81, 89, -9⟩, ⟨-17, 6, 0, -2, 24⟩),
  (⟨70, -50, 7, 16, -72⟩, ⟨-113, 23, 25, -24, 151⟩),
  (⟨128, 76, 54, 39, -7⟩, ⟨-123, 136, -159, 286, -86⟩),
  (⟨-87, -124, 30, 103, 37⟩, ⟨114, -124, 190, 305, 125⟩),
  (⟨-34105, 48157, -2312, -72355, 47203⟩, ⟨-90392, -57728, 30328, 19573, 1207⟩),
  (⟨-75240, -98833, 42452, 92085, -22277⟩, ⟨-68369, -166811, -179861, -16642, -19297⟩),
  (⟨-1942788, -645599, 562597, -70356, 11059⟩, ⟨-555884, 1561095, 28380, -24181, 1877⟩)
]
private def A_fac_6 : List (V5 ℤ × V5 ℤ) := [
  (⟨-11, 39, -104, 32, -10⟩, ⟨14, 14, -47, 16, 14⟩),
  (⟨-38, 34, 15, 116, 36⟩, ⟨26, -47, 55, 0, -57⟩),
  (⟨89, 0, -47, -3, -13⟩, ⟨22, 61, 2, -196, -124⟩),
  (⟨111, 77, 21, -36, -65⟩, ⟨294, -179, 35, -86, 180⟩),
  (⟨166, 319, -204, -243, 157⟩, ⟨-6, 248, 617, 188, 19⟩),
  (⟨49570, -71091, -7701, 55124, -30486⟩, ⟨21692, 40476, 24515, 30730, 15490⟩),
  (⟨-1052510, 178959, 558463, -89619, 5312⟩, ⟨1149846, 1376710, -187008, -54328, -7375⟩)
]
private def A_fac_7 : List (V5 ℤ × V5 ℤ) := [
  (⟨-51, 65, -27, -21, -20⟩, ⟨-55, 24, 16, -20, 15⟩),
  (⟨2, 45, -67, 116, -7⟩, ⟨29, -25, 4, 7, -1⟩),
  (⟨-46, 4, 51, 15, -16⟩, ⟨-3, -44, 85, -1, -113⟩),
  (⟨54, -51, -80, 15, 8⟩, ⟨8, 125, -65, -262, -155⟩),
  (⟨181, 96, -61, -147, -107⟩, ⟨139, -161, 184, -150, 97⟩),
  (⟨-222, 259, 215, -76, 8⟩, ⟨-18, -729, -726, -292, -71⟩),
  (⟨517792, -623059, -460372, 143298, -11368⟩, ⟨-1285513, -655023, 162551, -11727, -8266⟩)
]
private def A_fac_8 : List (V5 ℤ × V5 ℤ) := [
  (⟨31, -68, 84, -55, 30⟩, ⟨24, -9, -4, 1, -12⟩),
  (⟨9, 47, 19, -93, -50⟩, ⟨-52, 19, 20, -28, 63⟩),
  (⟨-88, -4, 73, 45, 2⟩, ⟨-16, 37, -61, 19, 65⟩),
  (⟨-120, -98, -34, 36, 34⟩, ⟨98, -57, 101, -339, 93⟩),
  (⟨-53, -22, 16, 30, 17⟩, ⟨44, -202, 248, 200, 188⟩),
  (⟨7, 190, 77, -33, 4⟩, ⟨-356, -1115, -645, -187, -43⟩),
  (⟨8669, -776057, -245899, 142614, -19070⟩, ⟨-964420, 64407, 151833, 12817, -5933⟩)
]
private def A_fac_9 : List (V5 ℤ × V5 ℤ) := [
  (⟨-12, 30, -63, 61, -36⟩, ⟨-14, 8, 3, -11, 3⟩),
  (⟨-52, -32, -19, 42, 40⟩, ⟨51, -34, -9, 57, -90⟩),
  (⟨29, 10, -43, -77, -40⟩, ⟨-36, -33, 106, -26, -100⟩),
  (⟨-138, 92, -1, -69, 44⟩, ⟨-3, 72, -60, -102, -53⟩),
  (⟨-177, -141, -73, -7, 55⟩, ⟨163, -169, 191, -201, 202⟩),
  (⟨-178, 292, -31, -129, 82⟩, ⟨-555, -947, -374, 119, 141⟩),
  (⟨-32500, 38901, -5551, -18534, 12315⟩, ⟨-2090, 18081, 45903, 66355, 32013⟩),
  (⟨-295068, -473990, 20401, 50529, -20729⟩, ⟨-528367, 192761, 56544, 43881, 1785⟩)
]
private def A_fac_10 : List (V5 ℤ × V5 ℤ) := [
  (⟨90, -47, -10, -6, -16⟩, ⟨17, 4, -23, -9, 34⟩),
  (⟨4, -24, -16, 21, 37⟩, ⟨-122, 53, 58, -85, 42⟩),
  (⟨-20, -53, -6, 5, 12⟩, ⟨-83, -52, 46, 195, 115⟩),
  (⟨-144, -102, -3, 68, 85⟩, ⟨222, -166, 109, -159, 227⟩),
  (⟨-268, -297, -160, -97, 144⟩, ⟨-154, -74, -549, -65, -15⟩),
  (⟨92457, 110113, 55993, 26945, -48641⟩, ⟨-152257, -343059, -38428, -87173, -26611⟩)
]

private def A_fac (k : ℕ) : List (V5 ℤ × V5 ℤ) :=
  match k with
  | 0 => A_fac_0 | 1 => A_fac_1 | 2 => A_fac_2 | 3 => A_fac_3 | 4 => A_fac_4
  | 5 => A_fac_5 | 6 => A_fac_6 | 7 => A_fac_7 | 8 => A_fac_8 | 9 => A_fac_9
  | 10 => A_fac_10 | _ => []

private def b1_vecs : List (V5 ℤ) := [
  ⟨-118, -39, 83, 0, 0⟩,
  ⟨109, 205, 252, 0, 0⟩,
  ⟨460261, -662075, 338418, 0, 0⟩
]
private def b2_vecs : List (V5 ℤ) := [
  ⟨-6, -67, 0, 0, 0⟩,
  ⟨-89, 8, 0, 0, 0⟩
]
private def rem_b_c0 : ℤ := 4037603059
private def rem_b_rest : List (ℕ × ℤ) := [(1, 20786704), (2, -23361208), (3, -15609824), (4, -27247915)]

private def l1_0_vecs : List (V5 ℤ) := [
  ⟨6, 28, -69, 47, -1⟩,
  ⟨67, -76, -7, 25, 5⟩,
  ⟨-83, -40, 45, 100, 54⟩
]
private def l2_0_vecs : List (V5 ℤ) := [
  ⟨13, 28, 42, 2, 0⟩,
  ⟨100, 13, -42, 39, 0⟩,
  ⟨-30, -36, 29, 118, 0⟩,
  ⟨428915, -901047, 467617, -281269, 0⟩
]
private def rem_l0_c0 : ℤ := 26345250408774
private def rem_l0_rest : List (ℕ × ℤ) := [(1, -100098779202), (2, 74362726194), (3, -461318341210), (4, -430716861324), (5, -30233679942), (6, 29515698490), (7, -8174753838), (8, -4936619982)]

private def l1_1_vecs : List (V5 ℤ) := [
  ⟨-41, 40, -17, -35, 65⟩,
  ⟨-68, 2, 81, -42, -45⟩,
  ⟨77, 62, -83, -172, -103⟩,
  ⟨-156, 152, -144, 144, -149⟩,
  ⟨-553, -959, -606, -263, -63⟩
]
private def l2_1_vecs : List (V5 ℤ) := [
  ⟨10, -28, 30, 30, 0⟩,
  ⟨-82, 13, 73, -31, 0⟩,
  ⟨-122, 55, -77, 168, 0⟩,
  ⟨403331, 801906, 395993, 211745, 0⟩
]
private def rem_l1_c0 : ℤ := 26832664001314
private def rem_l1_rest : List (ℕ × ℤ) := [(1, -25894093640), (2, -53986459151), (3, -188829178568), (4, 61539891428), (5, 62963273796), (6, -17178954957), (7, 2300355052), (8, -6912719402)]


private def b00_s1p : List (V6 T5) := [
  ⟨⟨-969, -1302, -2106, -923, -1051⟩, ⟨-316, -670, -480, -388, -91⟩, ⟨-81, 45, -146, 41, -126⟩, ⟨915, 848, 2209, 769, 1391⟩, ⟨112, 222, 146, 152, 21⟩, ⟨-244, -518, -574, -366, -335⟩⟩,
  ⟨⟨467063, 944129, 887490, 592747, 285710⟩, ⟨620099, 1191230, 1072333, 707167, 292452⟩, ⟨70913, 175383, 46991, -8429, -30028⟩, ⟨844999, 1458446, 1376885, 823835, 347744⟩, ⟨111260, 227538, 105835, 13313, -29110⟩, ⟨9922, 80305, -9749, 49916, -53650⟩⟩
]
private def b00_s1m : List (V3 T5) := [
  ⟨⟨20091, 5966, 37047, -5775, 22469⟩, ⟨8067, 43866, 29776, 51278, 3528⟩, ⟨-6035, -37805, -33331, -54885, -7046⟩⟩,
  ⟨⟨-39360, -20597, -96067, -20843, -56950⟩, ⟨33282, 21080, 81384, 17248, 48330⟩, ⟨-13226, 12464, -42267, 5253, -32856⟩⟩
]
private def b00_s2p : List (V3 T5) := [
  ⟨⟨-1677, -2922, -2087, -1031, -378⟩, ⟨-23, -47, 15, 35, 32⟩, ⟨1061, 1858, 1303, 616, 229⟩⟩,
  ⟨⟨-3633, -6204, -3836, -1519, -334⟩, ⟨-4867, -8289, -5115, -2062, -470⟩, ⟨-5870, -10035, -5968, -2438, -482⟩⟩
]
private def b00_s2m : List T5 := []
private def b00_s4p : List (V3 T6) := [
  ⟨⟨395, 1319, -663, 756, -795, 676⟩, ⟨158, 36, 643, 118, 948, 814⟩, ⟨-1189, -1802, -1789, -980, -499, -1341⟩⟩,
  ⟨⟨-6106, -20194, -10221, -14254, -4636, -2968⟩, ⟨-16313, 18405, -47746, 41880, -37071, 15308⟩, ⟨24131, -81426, 97797, -120910, 81478, -45325⟩⟩,
  ⟨⟨-29477, 39860, -261487, 41203, -194664, 95285⟩, ⟨67256, 99907, 162885, 86170, 173077, 158045⟩, ⟨105084, 257781, 191274, 107463, 132199, -161364⟩⟩,
  ⟨⟨-423790, -907668, -1052684, -784250, -574866, -160677⟩, ⟨-360123, -693577, -445472, -390473, 24087, 91106⟩, ⟨-272995, -293978, -312558, 253850, -28242, -37206⟩⟩
]
private def b00_s4m : List T6 := [
  ⟨35283, -2991, 29287, 31503, -6204, 23461⟩,
  ⟨-66050, 225070, -119430, 155303, -53813, 54347⟩
]
private def b00_s5p : List (V6 T6) := [
  ⟨⟨889, 1006, 1526, 566, 476, -170⟩, ⟨157, 740, 599, 611, 369, 371⟩, ⟨-915, -2120, -1383, -1576, -674, -645⟩, ⟨-538, -707, -1810, -538, -1450, -659⟩, ⟨-156, -74, -91, -203, -79, -133⟩, ⟨419, 1381, 1427, 1020, 400, -243⟩⟩,
  ⟨⟨-69641, -211935, -163125, -178005, -96821, -59645⟩, ⟨-46130, -50265, -45965, -10601, 6161, 31215⟩, ⟨-91818, -208699, -139024, -152217, -68550, -61871⟩, ⟨65690, 190184, 107223, 187159, 40359, 16727⟩, ⟨-4539, 3878, 4859, -11705, -7877, -21044⟩, ⟨7672, 58983, 56162, 36577, 3615, -22409⟩⟩,
  ⟨⟨-196727, -339997, -370936, -213458, -132658, -6024⟩, ⟨-235292, -498090, -390368, -300802, -98293, -25903⟩, ⟨-9959, -48334, -1205, 25109, 23785, 7021⟩, ⟨-326216, -589245, -514752, -351627, -144517, -16831⟩, ⟨-4093, 39566, -5298, 84760, 35593, 76657⟩, ⟨60717, 21486, 57842, 25662, 73639, 53194⟩⟩
]
private def b00_s5m : List (V3 T6) := [
  ⟨⟨1435, -264, 2418, 100, 729, -1477⟩, ⟨191, -390, 289, -1835, 44, -728⟩, ⟨1328, 4592, 4879, 4017, 320, -1927⟩⟩,
  ⟨⟨-33072, 25428, -28647, 43365, -2790, 36355⟩, ⟨-60758, -118837, -170001, -100251, -64512, 16788⟩, ⟨-109, -28622, 17753, 33564, 47632, 43961⟩⟩,
  ⟨⟨-417116, -811110, -861617, -668507, -451030, -155216⟩, ⟨-23428, -27250, -23291, 26147, 46062, 62947⟩, ⟨117528, 217166, 190330, 185120, 105841, 68941⟩⟩
]
private def b00_s6p : List (V3 T5) := [
  ⟨⟨-84224, -150265, -158718, -93186, -62228⟩, ⟨174404, 286589, 187506, 68273, 24193⟩, ⟨335624, 590909, 378805, 177352, 56077⟩⟩,
  ⟨⟨-2977786, -5138119, -3755980, -1739418, -754951⟩, ⟨-1368671, -2418810, -1359482, -593754, -40216⟩, ⟨-520555, -707889, -135362, 175377, 239251⟩⟩
]
private def b00_s6m : List T5 := []
private def b00_edge : List (V6 T6) := [
  ⟨⟨-45, -141, -49, -141, -101, -158⟩, ⟨-269, 294, -14, 121, 266, -61⟩, ⟨-489, -862, -1152, -454, -866, -254⟩, ⟨543, -660, 814, -311, 32, -484⟩, ⟨172, 1182, 463, 508, -64, -15⟩, ⟨1020, 1566, 1232, 1184, 1221, 1628⟩⟩,
  ⟨⟨-296, -804, 851, -802, 843, -706⟩, ⟨-492, 1146, -588, 782, -927, -1179⟩, ⟨755, 3027, 310, 2178, -285, 1187⟩, ⟨1216, -2345, 1036, -1929, -1580, -3373⟩, ⟨768, 3205, 3194, 2115, 1553, 2189⟩, ⟨-698, -3617, -3062, -1897, 267, 2612⟩⟩,
  ⟨⟨-4196, -6399, 6893, 6388, 19452, 8848⟩, ⟨19165, 3758, -17288, 4802, -46606, 791⟩, ⟨6812, 30172, 15475, 12586, 47724, 44893⟩, ⟨-31166, 10156, -68398, -24049, -21148, -3071⟩, ⟨25041, 21571, 61341, 44239, 70624, 60653⟩, ⟨42862, 64776, 84631, 29544, -16382, -88383⟩⟩,
  ⟨⟨31235, 58094, 139821, 50781, 94082, -5343⟩, ⟨-68468, -57352, -144505, -78546, -114771, -93636⟩, ⟨60984, 192075, 94860, 161097, 40180, 73292⟩, ⟨20562, -136604, 25495, -58581, -55168, -119643⟩, ⟨-131966, -220498, -173395, -180839, -79157, 13144⟩, ⟨99591, 108755, 84998, 75767, 70929, 120097⟩⟩,
  ⟨⟨-103671, -208168, -188775, -225129, -107287, -77681⟩, ⟨151938, 234471, 391569, 196950, 226897, -20338⟩, ⟨-57880, -139993, -16280, -67584, -77387, -135509⟩, ⟨-389514, -720985, -646970, -421986, -328627, -127240⟩, ⟨-99138, -243981, -129195, -61069, -110403, -69633⟩, ⟨-12623, 97363, -78588, -45515, -71001, 36581⟩⟩,
  ⟨⟨-648932, -1359400, -1356302, -1021662, -619313, -183808⟩, ⟨-812684, -1586224, -1486206, -1060740, -567733, -84914⟩, ⟨-191737, -334706, -257317, -112511, -22561, 21067⟩, ⟨-225931, -387069, -173646, -41733, 171697, 116170⟩, ⟨-208303, -164048, -78246, 243266, 251170, 208024⟩, ⟨-68859, -220406, -105481, -72807, 45482, 10306⟩⟩
]
private def h00_0 : T11 := ⟨-873540757614944162, -7680680279615184, -20045910662377410, -10267056534932064, -13912467226428168, -7071128438578656, -4424191361583429, 1103402280169704, -1975877262926934, -1356358152971736, -339320720069625⟩
private def h00_r : List (ℕ × ℕ × T11) := [
  (0, 1, ⟨16247407876454490, 3116282684635848, -9048129805734702, -7393335333451920, -6590706501438360, -3330610486195152, 2523825804216909, 3675823294959324, 436162053005886, -288419933235012, 732768509928417⟩),
  (0, 2, ⟨10920427921191534, 6192378496694832, -5446765042073730, -4034851067338848, -4640439386312136, -3557910592633824, -303528557312229, 440982771285096, -1168691229686694, -1449644587011672, 281650903510119⟩),
  (0, 3, ⟨1659279241339814, -217058483977488, -5975252243117802, -4182376041605472, -3715290039797736, -2276629912435296, -1142747846059881, 33952577619336, -567297366653118, -281684920677048, 101982276034899⟩),
  (0, 4, ⟨-1305290765322606, -4133488685407944, -4501567899355038, -3827333128374000, -3335454430213176, -2560970919674160, -938253120625899, -187304287257948, -239060527700826, -376921128657852, -49599240772215⟩),
  (1, 1, ⟨29238055682894064, 12992169917184720, -397068670931616, -3472411952310240, -1306465238562240, -1211690360896800, 6879546106953264, 4732755661006680, 837466701547728, -2527577390142504, 337776795835248⟩),
  (1, 2, ⟨15735682087750722, 13355250615841440, -10197741182502, -304195091083584, -1050437137428984, -1496956910966976, 2548414767644769, 3126944443414896, 443511342059190, -931670529410064, 624697160733381⟩),
  (1, 3, ⟨3020891398267314, 451927941941832, -3882895270259166, -4256207754963408, -1978513185051960, -2352824744775888, 369331400232309, 1352547988781916, 286568461318278, 329293562447868, 124262001749097⟩),
  (1, 4, ⟨881995788268806, -2422430647395408, -3582610459417938, -3661602014381280, -1920629421041640, -1617391380730464, 3035252072691, 111985957135848, -411039253722654, -126462477601368, 35327680423263⟩),
  (2, 2, ⟨3943108699421724, -2358320731839552, -11469805359926580, -9563345084792832, -7222451021464464, -3864750118397952, 103598132191614, -417102428381472, -1631269305618060, -796408013160096, 281460606477750⟩),
  (2, 3, ⟨1835147941776546, 1790079597730848, -429988018700094, 309838557842112, 786949801452552, 828185114083392, 1694823632828997, 1385094276952752, 600550089937494, -82122120511440, 241275010671609⟩),
  (2, 4, ⟨78735366781296, 175317794203704, -1308114766449312, -955474186460784, -807199271288640, -554929492820400, -245997853711824, 253362322918116, -318334783999536, -158236003078908, -75396118168464⟩),
  (3, 3, ⟨563459994907024, -405346070310000, -1223325758120016, -507915095848416, -763692821110848, 28217542957536, -61697838821448, -361934448214728, -48571881004368, 5639907810360, 64379410718616⟩),
  (3, 4, ⟨-173556043032144, -524993923990416, -624146894779536, -587373963981408, -325147544252736, -355058389408224, -23262877683048, -61727713474680, -32222102650992, -60015583451064, -39510568642056⟩),
  (4, 4, ⟨-638617341610302, -1364162285856600, -1270711842831246, -1022206579820112, -792311288451960, -580334613541392, -321259812568515, -175272340843476, -109454476069962, -61585641923700, -5750863824303⟩)
]


private def b11_s1p : List (V6 T5) := [
  ⟨⟨585, 781, 238, 136, 1041⟩, ⟨-242, -581, -668, -306, 363⟩, ⟨-769, -1259, -875, -384, 34⟩, ⟨66, 263, 498, 398, -624⟩, ⟨-315, -325, 58, 121, -50⟩, ⟨472, 1045, 922, 566, 399⟩⟩,
  ⟨⟨530, 148, 1294, 595, 293⟩, ⟨-993, -206, -1153, 222, -784⟩, ⟨-1050, 1362, -1958, 576, -508⟩, ⟨310, -125, -61, -288, 159⟩, ⟨320, 1022, -567, 241, 614⟩, ⟨-142, -761, -806, -352, 159⟩⟩,
  ⟨⟨-827, -233, -552, 339, -732⟩, ⟨-53, 284, 530, 571, -130⟩, ⟨-827, -1109, -1067, -237, -146⟩, ⟨-527, -392, -411, 163, 735⟩, ⟨-1602, -1112, -2234, -147, 78⟩, ⟨-777, 325, -1065, 384, 8⟩⟩,
  ⟨⟨715, -627, 1412, -137, -382⟩, ⟨-88, -665, 126, -202, -337⟩, ⟨-37, -1322, -158, -512, 45⟩, ⟨-82, -334, -277, -196, 1044⟩, ⟨603, -2237, 533, -912, 916⟩, ⟨583, -2106, 666, -830, 470⟩⟩,
  ⟨⟨-472, -244, -1704, -536, 1381⟩, ⟨-1151, -1887, -2385, -1024, 920⟩, ⟨175, -399, 207, -624, -539⟩, ⟨-1062, -898, -1241, 1, -1128⟩, ⟨-140, -330, 73, -753, -2143⟩, ⟨-860, -1550, -1240, -1291, -1426⟩⟩,
  ⟨⟨986, 1099, 1197, 636, 2288⟩, ⟨1581, 3068, 1677, 888, 432⟩, ⟨-115, 891, -357, -37, -566⟩, ⟨1079, -242, 133, -1703, -3403⟩, ⟨-446, -1853, -1016, -1630, -1698⟩, ⟨-152, -1161, -211, -829, -508⟩⟩,
  ⟨⟨-713, -1323, -647, -528, -555⟩, ⟨300, -2200, 915, -1018, -652⟩, ⟨-463, 200, -500, 62, -340⟩, ⟨2472, -4996, 4123, -2444, -515⟩, ⟨107, -273, 362, -200, -198⟩, ⟨-251, 901, -265, 388, -88⟩⟩,
  ⟨⟨201, -2285, 2450, -621, -2641⟩, ⟨-930, -1873, 1794, -170, -3746⟩, ⟨-260, -573, 496, -8, -590⟩, ⟨-3090, 692, 128, 1377, -5450⟩, ⟨-864, 596, 15, 643, -925⟩, ⟨-66, 165, 210, 185, 8⟩⟩,
  ⟨⟨-850, -3369, -509, -247, 1531⟩, ⟨-265, 736, -835, 476, 138⟩, ⟨-108, 1594, -513, 865, 117⟩, ⟨-2254, -3907, -6635, -3903, -880⟩, ⟨496, -298, -484, -280, 1460⟩, ⟨2527, 2777, 3555, 1689, 1865⟩⟩,
  ⟨⟨-461, -5972, -3404, -4280, -635⟩, ⟨1925, 381, -1952, -3189, -1684⟩, ⟨-686, -616, -2575, -984, -374⟩, ⟨5628, 7430, -218, -3033, -1551⟩, ⟨492, 13, -1991, -1263, 633⟩, ⟨616, -190, 220, -23, 706⟩⟩,
  ⟨⟨-360664, 128055, -336791, 174165, -155228⟩, ⟨-276920, 256449, -205868, 210984, -221679⟩, ⟨-58696, 12061, -51496, 24971, -36158⟩, ⟨6299, 16974, 163110, 45829, -170925⟩, ⟨115931, -196559, 178198, -79981, 71145⟩, ⟨111343, -94149, 162409, -30565, 80675⟩⟩,
  ⟨⟨-466420, -1264489, 106694, 243209, 953417⟩, ⟨-293101, -182161, 416300, 677558, 594312⟩, ⟨-123343, 236704, -53089, 204439, -54672⟩, ⟨-117723, 245449, 544583, 632871, 147063⟩, ⟨-2315, -39793, 28290, -6764, -57585⟩, ⟨107743, -118412, 136975, -58948, 37936⟩⟩
]
private def b11_s1m : List (V3 T5) := [
  ⟨⟨-732, 1244, -1151, 338, -369⟩, ⟨447, -790, 608, -432, -73⟩, ⟨1528, -1965, 2216, -858, 187⟩⟩,
  ⟨⟨-1088, 128, -478, 1419, 2288⟩, ⟨550, 1820, 1394, 1435, 1140⟩, ⟨-633, -1139, -761, -326, 231⟩⟩,
  ⟨⟨1648, -1431, 2820, -364, 1051⟩, ⟨-1257, -5066, -1593, -2031, -170⟩, ⟨-3487, -8577, -4979, -3630, -1194⟩⟩,
  ⟨⟨-69342, 47521, -98067, 17897, -47022⟩, ⟨-44995, 17613, -64261, 6038, -29816⟩, ⟨-37062, -2421, -53134, -1978, -25596⟩⟩,
  ⟨⟨-488082, -1242757, -600166, -406982, 130173⟩, ⟨2351, -217002, 65911, -36887, 65590⟩, ⟨71268, -32607, 126719, -1734, 23662⟩⟩
]
private def b11_s2p : List (V3 T5) := [
  ⟨⟨717, 614, -1580, -1449, 28⟩, ⟨39, 480, 661, 804, 579⟩, ⟨-938, -1020, 700, 1009, 213⟩⟩,
  ⟨⟨327, 231, 127, -272, -492⟩, ⟨-2175, -3363, -1563, -282, 103⟩, ⟨588, 2451, 3122, 2840, 1606⟩⟩,
  ⟨⟨1849, 805, -3240, -4023, -1828⟩, ⟨1566, 810, -2314, -3045, -1488⟩, ⟨2718, 3002, -496, -2073, -1298⟩⟩,
  ⟨⟨-96, -851, -1541, -1410, -623⟩, ⟨-3099, -5745, -4234, -2240, -651⟩, ⟨-3139, -5585, -3866, -1841, -418⟩⟩,
  ⟨⟨-6350, -10167, -5033, -1235, -19⟩, ⟨-12, 313, 816, 728, 236⟩, ⟨530, 1010, 902, 512, 89⟩⟩
]
private def b11_s2m : List T5 := [
  ⟨-3135, -5961, -4534, -2534, -829⟩
]
private def b11_s4p : List (V3 T6) := [
  ⟨⟨-965, 252, -1002, -1876, -2028, -2374⟩, ⟨1, 1237, 267, -334, -693, -1337⟩, ⟨403, -1150, 775, 1080, -271, 952⟩⟩,
  ⟨⟨-1598, -5216, -2574, -2023, -2009, 1056⟩, ⟨480, -620, 394, 344, 365, 1502⟩, ⟨-1289, 532, -1739, -1234, 1348, -1005⟩⟩,
  ⟨⟨-344, 156, -1788, -565, 1420, -306⟩, ⟨-2039, -3994, -4209, -2088, 29, -152⟩, ⟨-484, -4089, -1566, -598, -1467, 1129⟩⟩,
  ⟨⟨67, 212, 3605, 847, -3358, -731⟩, ⟨-2179, -1696, 541, -1856, -4439, -2462⟩, ⟨-2693, 891, -1505, -2249, -168, -2842⟩⟩,
  ⟨⟨-529, 281, 309, 1124, 1475, -150⟩, ⟨1533, 3809, 3220, 2195, 776, -473⟩, ⟨-2722, -5628, -3525, -2882, -3161, -893⟩⟩,
  ⟨⟨5886, 6524, -4640, -7035, -2367, -601⟩, ⟨4705, 5357, -7040, -4910, 3542, 808⟩, ⟨2361, 6463, -4495, -6441, -5931, -7961⟩⟩,
  ⟨⟨8339, -20480, -5971, -7949, -10145, 20053⟩, ⟨26568, -34181, 32445, -1597, -50885, 41168⟩, ⟨28091, -2001, 61188, -25083, -96872, 12543⟩⟩,
  ⟨⟨391235, 278657, 225412, -180398, -434872, 80077⟩, ⟨255186, -173687, 66209, 27714, 22130, 473918⟩, ⟨-107836, -275718, -140755, 9429, 299626, 277964⟩⟩
]
private def b11_s4m : List T6 := [
  ⟨4507, 4291, 6614, 5031, 1811, 3456⟩,
  ⟨5598, 409967, -15056, -116430, -19562, -307839⟩
]
private def b11_s5p : List (V6 T6) := [
  ⟨⟨746, -702, 619, 189, -642, 1458⟩, ⟨611, -961, 404, 127, -652, 1663⟩, ⟨105, -136, -270, -74, 19, 339⟩, ⟨472, -391, 389, -91, -959, 1215⟩, ⟨176, 253, -330, -113, -17, 234⟩, ⟨115, -85, -305, 8, 109, 306⟩⟩,
  ⟨⟨-586, -505, 128, 306, -494, -133⟩, ⟨-535, -184, 196, 68, -815, -290⟩, ⟨152, -179, 995, 1413, 984, 1021⟩, ⟨-697, -430, -566, -147, 53, 338⟩, ⟨-508, -1020, 273, 1337, 1734, 1148⟩, ⟨-1242, -1379, -892, -257, 355, -401⟩⟩,
  ⟨⟨54, 203, 85, -220, -505, -254⟩, ⟨-18, 25, 92, 219, 106, 40⟩, ⟨-1194, -2231, -1605, -720, -185, 111⟩, ⟨-288, -518, -53, 881, 1101, 497⟩, ⟨-1404, -2749, -1790, -534, 63, 348⟩, ⟨219, 93, 377, 601, 427, 508⟩⟩,
  ⟨⟨-928, -563, 360, -381, -1342, -1257⟩, ⟨933, 2091, 2703, 852, -907, -667⟩, ⟨-280, 358, 424, 248, 202, -648⟩, ⟨1042, -424, 1620, 601, -340, 1474⟩, ⟨-136, 285, 630, 857, 1265, 2⟩, ⟨442, 2237, 1573, 1085, 920, -842⟩⟩,
  ⟨⟨1449, 3594, 3065, 2334, 1167, 381⟩, ⟨-593, -797, -10, -891, -1726, -1016⟩, ⟨629, 1102, 1052, 724, 137, 668⟩, ⟨698, 3, 337, -424, 432, -191⟩, ⟨-470, -865, -598, -250, 305, 171⟩, ⟨505, 1115, 1009, 987, 614, 734⟩⟩,
  ⟨⟨-1133, -699, 329, 1500, 1866, 114⟩, ⟨511, 1650, 2122, 1025, -3, -581⟩, ⟨101, 866, 679, -177, -543, -723⟩, ⟨-107, -2148, -768, -2506, -3022, -364⟩, ⟨-1285, -1981, -1583, -2075, -1510, -1042⟩, ⟨-1003, -516, -761, -1102, -734, -1240⟩⟩,
  ⟨⟨1967, 1098, 1240, 809, 222, 1445⟩, ⟨2601, 3939, 2254, 2168, 1987, 1409⟩, ⟨287, -605, -194, 549, 792, 799⟩, ⟨306, 4816, 127, 301, 904, -1867⟩, ⟨-5, -99, -645, 268, 608, 296⟩, ⟨-425, -1799, -1284, -447, 19, 364⟩⟩,
  ⟨⟨-57, -2027, -981, 824, 1843, 1968⟩, ⟨1210, 659, -267, 1028, 2417, 1609⟩, ⟨901, 894, 463, 902, 1096, 702⟩, ⟨-1029, -1791, -5656, -2518, 2760, 271⟩, ⟨391, 473, -918, 371, 1768, 458⟩, ⟨1882, 2998, 2282, 2105, 1545, 703⟩⟩,
  ⟨⟨-933, 92, 926, 2750, 3716, 381⟩, ⟨-878, -1263, 827, 2630, 3544, 1006⟩, ⟨131, 1580, 852, 41, -63, -1161⟩, ⟨942, -2423, 2209, 4331, 5135, 4283⟩, ⟨-53, 584, 413, -350, -30, -965⟩, ⟨-1425, -869, -1445, -1747, -1106, -1791⟩⟩,
  ⟨⟨23244, -13172, 36838, -12657, -52213, -6878⟩, ⟨18380, -20455, 7585, -33892, -32184, -14763⟩, ⟨-7775, 7870, -16197, -18965, 2339, -44111⟩, ⟨23316, 8327, -36043, -40285, 67464, -8987⟩, ⟨-13622, 30895, -38055, -22088, 46702, -65701⟩, ⟨-27104, 1745, -35568, -27238, 2180, -62668⟩⟩,
  ⟨⟨-52587, -155573, 85074, 78287, -22244, 50076⟩, ⟨-85146, -121892, 102652, 87039, -16609, -20351⟩, ⟨-3801, -1251, 1054, 9248, 3302, -15644⟩, ⟨-157275, 16873, 91088, 61081, 19251, -211893⟩, ⟨-18199, 38444, -25097, -6556, 10866, -73115⟩, ⟨47327, 23661, 16419, 41246, 31492, 44731⟩⟩,
  ⟨⟨-240715, -328153, -206999, 91272, 236236, 109571⟩, ⟨-65098, -114514, -93434, -117969, -120485, -81457⟩, ⟨37581, 45477, 56895, 42162, 6923, 75168⟩, ⟨424005, 448537, 152656, -84378, 69854, 48954⟩, ⟨-64081, -152215, -152602, -99488, 47576, 24599⟩, ⟨-18243, 72981, 40637, 42950, 51554, 1742⟩⟩
]
private def b11_s5m : List (V3 T6) := [
  ⟨⟨-974, 769, 841, 527, 612, -1596⟩, ⟨129, 2223, 1129, -368, -1014, -2118⟩, ⟨-126, -34, -280, -1096, -1621, -1052⟩⟩,
  ⟨⟨1471, 227, -331, -1364, -2171, 542⟩, ⟨-411, -806, -1767, -1931, -1321, -682⟩, ⟨133, 2621, 72, -1174, -771, -2259⟩⟩,
  ⟨⟨2513, -211, 1524, 2543, 1513, 4152⟩, ⟨236, -452, -459, 265, 772, 1024⟩, ⟨-3355, -2966, -4552, -3634, -1018, -2659⟩⟩,
  ⟨⟨-2925, -476, -1690, -2490, -1515, -4093⟩, ⟨-2868, -4239, -3110, -2479, -1829, -1397⟩, ⟨-1728, -6207, -2694, -990, -1192, 1883⟩⟩,
  ⟨⟨173143, 367803, 192048, 23139, -62072, -78806⟩, ⟨3301, -42204, -26045, -11922, -9974, 35996⟩, ⟨14534, -60658, 11209, 47023, 29298, 84672⟩⟩
]
private def b11_s6p : List (V3 T5) := [
  ⟨⟨-125, 69, -377, 245, 1474⟩, ⟨218, 446, -943, -337, 1486⟩, ⟨384, 673, -1083, -498, 1814⟩⟩,
  ⟨⟨556, 162, -1006, -1062, 331⟩, ⟨-864, -380, 1407, 2044, 1841⟩, ⟨-1718, -1063, 1419, 2563, 1808⟩⟩,
  ⟨⟨2911, -3138, 776, -4004, -454⟩, ⟨1409, -3891, 23, -3108, 456⟩, ⟨3673, 2179, 3826, 156, 1983⟩⟩,
  ⟨⟨1042, -3758, 890, -1639, 2250⟩, ⟨-84, -5042, 57, -1741, 1243⟩, ⟨-2642, -9351, -3818, -4018, -620⟩⟩,
  ⟨⟨204045, -179647, -55652, -264550, 241581⟩, ⟨636899, 688230, 709042, 172860, 188037⟩, ⟨215838, -112765, 23972, -299707, -221997⟩⟩,
  ⟨⟨-28571, -16469, 1940339, 1433385, 754567⟩, ⟨80691, -349766, 637202, 209130, 194804⟩, ⟨261160, -119845, 623686, 161590, 287807⟩⟩,
  ⟨⟨-4043741, -5084612, -1380233, 1075160, 324878⟩, ⟨-404260, 89877, 396793, 669642, -162171⟩, ⟨217641, 664811, 596927, 463216, -100594⟩⟩
]
private def b11_s6m : List T5 := [
  ⟨-3335, -6863, -5050, -3197, -1843⟩
]
private def b11_edge : List (V6 T6) := [
  ⟨⟨-199, -581, -685, -1568, -1713, -773⟩, ⟨331, 583, 86, 223, 1023, 113⟩, ⟨-96, 513, 3, 116, 606, -403⟩, ⟨-28, 338, 58, -638, 2, -527⟩, ⟨-232, -680, 734, 566, 618, -41⟩, ⟨-414, -250, 80, -275, 28, -567⟩⟩,
  ⟨⟨622, -167, -229, -67, 270, 892⟩, ⟨774, -215, -431, 286, 1283, 1530⟩, ⟨-322, -774, -757, -744, -597, -158⟩, ⟨300, -164, 19, -399, -856, 125⟩, ⟨178, 317, -238, -240, 112, 71⟩, ⟨129, 963, 423, -461, -1164, -1007⟩⟩,
  ⟨⟨-427, 723, -756, 206, 1409, -758⟩, ⟨-167, 1092, -1188, -537, 781, -1194⟩, ⟨510, 634, 0, -329, -354, -207⟩, ⟨140, 455, -28, -247, -663, -1360⟩, ⟨1071, -549, -598, 67, 370, 551⟩, ⟨635, -757, 297, -287, -1214, 190⟩⟩,
  ⟨⟨233, -1124, 60, -90, -280, 935⟩, ⟨861, -867, 506, -388, -1050, 1101⟩, ⟨1516, 2311, 1634, 421, -165, -7⟩, ⟨630, 446, -55, -368, 253, 87⟩, ⟨854, -436, -885, -1125, 113, 643⟩, ⟨91, -466, -800, -1244, -816, -429⟩⟩,
  ⟨⟨-602, -744, -1860, -543, 448, 169⟩, ⟨-1016, -692, -2517, -549, 934, 121⟩, ⟨1021, 1035, 1542, 1789, 846, 1387⟩, ⟨-233, -974, 304, 520, -777, 1048⟩, ⟨-1322, 241, -446, 30, -406, -298⟩, ⟨114, 1909, 1288, 1161, 284, -105⟩⟩,
  ⟨⟨340, -541, 147, -1329, -1979, -352⟩, ⟨-41, -2741, -1246, -2592, -2839, 44⟩, ⟨-304, -1339, -1318, -1239, -281, 13⟩, ⟨-132, 580, -1106, -2291, -457, -2166⟩, ⟨1253, -1857, -842, -1346, 455, 909⟩, ⟨2428, 1797, 2461, 1389, 1609, 1220⟩⟩,
  ⟨⟨-117, 330, 803, 773, 878, -162⟩, ⟨20, 734, 1800, 1882, 1797, -45⟩, ⟨-315, 1065, 157, 88, 726, -1140⟩, ⟨-2126, -3016, -3455, -2157, -279, -941⟩, ⟨-2283, -4063, -2676, -2349, -2516, -1730⟩, ⟨317, 273, -25, 79, 427, 61⟩⟩,
  ⟨⟨2018, 2344, 791, 491, 1682, 899⟩, ⟨1555, 577, -259, 1239, 3870, 2122⟩, ⟨424, 888, -31, 1318, 3344, 848⟩, ⟨1829, 3269, -815, -950, 3155, -44⟩, ⟨2132, 143, 15, -698, 855, 732⟩, ⟨1376, 707, 432, 1294, 3970, 1966⟩⟩,
  ⟨⟨-1649, -3364, -4089, -1635, 1441, 598⟩, ⟨-1332, -2607, -3732, -1543, 1318, 227⟩, ⟨-1726, -2738, -2866, -912, 1199, 166⟩, ⟨463, -108, -2693, -675, 2741, 1511⟩, ⟨761, 638, -2051, -2101, -847, -449⟩, ⟨-2171, -4376, -4841, -1926, 1522, 1001⟩⟩,
  ⟨⟨-296, 263, -2674, -3073, -1064, -1653⟩, ⟨1797, 5824, 1158, -2194, -2268, -3778⟩, ⟨-74, 4459, 82, -1905, -1452, -4374⟩, ⟨-1069, 419, -8226, -2531, 3640, 317⟩, ⟨2425, 14073, -1945, -2469, -622, -7059⟩, ⟨2018, 7060, -366, -21, 144, -1853⟩⟩,
  ⟨⟨-4989, -7344, -2698, 1121, 577, 729⟩, ⟨896, 2861, 4618, 3801, -1037, 555⟩, ⟨204, -5179, -232, 2535, 1710, 5714⟩, ⟨2543, 17543, 10809, 302, -7166, -12459⟩, ⟨-4948, 3192, -4064, -9854, -10295, -12722⟩, ⟨-692, -842, 837, 938, 1073, 194⟩⟩,
  ⟨⟨16105, 27874, -1633, -26776, -10303, -18517⟩, ⟨-10808, -9645, -15915, -20656, 9172, -23454⟩, ⟨-18930, 33908, -11945, -16865, 13302, -53395⟩, ⟨60848, 3927, 28610, 140, -17281, 65818⟩, ⟨51050, -29469, 80420, -27404, -167401, 5740⟩, ⟨14423, 12830, 3085, -11431, -11043, 4204⟩⟩,
  ⟨⟨149941, 197037, 62531, -18212, -81631, 24163⟩, ⟨89263, 62930, -89435, -78957, -65492, 72852⟩, ⟨76474, -84891, 62353, 149611, 106162, 244014⟩, ⟨-93832, -169276, -98205, -245310, -296311, -106915⟩, ⟨81778, 189072, 149858, -37373, -91014, -13514⟩, ⟨-122140, -199801, -86766, -38097, 30801, 34929⟩⟩,
  ⟨⟨-115898, -264239, -261023, -65512, 77316, 87509⟩, ⟨296326, 452260, 204742, 19284, -122157, 5356⟩, ⟨42499, -144613, -52560, -9074, -29599, 165232⟩, ⟨14899, -208391, 43910, 42095, -26269, 153080⟩, ⟨155865, -87188, 17156, -65661, -55314, 243054⟩, ⟨79525, 25926, 78259, 91060, 127889, 136058⟩⟩,
  ⟨⟨-240348, -372991, -20380, 152559, 190463, 53795⟩, ⟨-153777, -289846, 167830, 226601, 130737, 50711⟩, ⟨4391, 77614, 49936, 9716, 44124, -75730⟩, ⟨-142936, -128480, -104713, -124950, -58490, -240571⟩, ⟨285599, 174205, 395598, 175967, -38544, 1234⟩, ⟨146387, -24936, 92779, 24760, 20794, 76147⟩⟩
]
private def h11_0 : T11 := ⟨-912357517567675230, -18670238471852040, -6628923605197590, -128736373630320, -3465113068265592, -12769204087022256, -2577763966209207, -5811501795838908, -10973244346949418, -1090687364341788, -1744323132975411⟩
private def h11_r : List (ℕ × ℕ × T11) := [
  (0, 1, ⟨-5543294788221570, 12393550775747784, 20725073457413670, 26024121300709104, 21089363575950072, 10293543761927088, 5701671897851295, -941783862442596, -3842100273721206, 1537050250402044, -98951665587909⟩),
  (0, 2, ⟨-7337376604989822, -3600377310125952, 687433291826490, -1322745712547328, -1066046813835768, 1280537161039104, 3974969805376977, 1904287931726784, -4869820808823690, -1262666159658816, 130755935240181⟩),
  (0, 3, ⟨-889472118786906, 3979639798513968, 8169269700793902, 8146002358087968, 5737561407698328, 3483380466920736, 3150771648500403, 1548627093207912, 31948324125378, 663775368351528, -247220466924513⟩),
  (0, 4, ⟨-10658567468612352, -10066515101364360, -5336568178861392, -3117395301319920, -2637494301879552, -3312477073700400, 125435903754360, -1375871717085372, -2705118688425984, -583757857960860, -650841863187240⟩),
  (1, 1, ⟨1306574220405628, -9847604434834536, -19840535256357636, -2922572340754608, 5571267387847536, 10869290506904784, -4806399898533066, -236638108431276, 6216792363198996, 2117212453807860, -837266529343026⟩),
  (1, 2, ⟨-6134550673412780, 725786499940464, -1133366559040476, -4570256948748000, -3185806052780976, 3178481406113568, -6634661988789798, -6452125824301176, -4288475111404452, -428279218190904, 43371602877954⟩),
  (1, 3, ⟨-428823774752284, -4007517933688512, -6453482439378948, -3919402336896384, -2926208120881776, -760546522234176, -2335490382201834, -991963055765376, 1606018982484876, 1004708135127552, 101938725047790⟩),
  (1, 4, ⟨-2102787222512606, 5508816237175608, 10659639847488354, 9262225495812240, 7851151582029576, 2139437806097232, 3754659354885333, -1142084686231836, -3222848763052074, -145019239605756, -111796349217591⟩),
  (2, 2, ⟨9414705915695290, 4276893920004960, -8962491614366430, -9976509275277120, -4528996017894936, 3647039402731968, 3961860559669845, 392995926467088, -3427669075647906, -1084307464950768, 1922350744665993⟩),
  (2, 3, ⟨-645846035897098, 1975295094056016, 5319384701015070, 3737864535872352, 223061701510872, 1599523049240928, -1860011188236789, -53157184313064, 1360159608900402, 256069842749400, 78893199588567⟩),
  (2, 4, ⟨-3423713657843132, -2601469117887696, 279628890649188, -245829870100320, -1361430024573936, -1564102910531040, 407868520319034, -542434607669016, -1902391465463892, -482172237412056, 47996233398114⟩),
  (3, 3, ⟨1174524746808988, -921737832413040, -1112850935882604, -484399435405728, -1763096348871312, -633680673702240, -1102785304346478, 620648482418520, 1661614722454260, 177925448271384, 58733488871130⟩),
  (3, 4, ⟨-1045388747963116, 19084728129888, 1622948047868388, 1416521283280704, 571304001244752, -41275963913664, 496341669682362, 69015660498000, -224641488922980, -111793323249456, -99719402027166⟩),
  (4, 4, ⟨-456224336600048, -470855049930504, 154493362957080, 247665671480592, 688464656064, 130264249849296, 379844914250844, 214072416791556, -69340402964688, -181432437166044, -132045408952692⟩)
]


private def b01_s1 : List (V9 T5) := [
  ⟨⟨-9, 99, -68, 27, 713⟩, ⟨-239, -385, -363, -60, 884⟩, ⟨212, 383, 343, 251, 355⟩, ⟨-245, 407, -217, 402, 776⟩, ⟨-721, -253, -999, 150, 969⟩, ⟨484, 1348, 938, 816, 637⟩, ⟨-105, 324, -26, 325, 101⟩, ⟨-17, 712, 254, 658, 157⟩, ⟨-180, -110, -257, -38, -182⟩⟩,
  ⟨⟨-511, -721, -949, -572, -11⟩, ⟨334, 956, 741, 602, 893⟩, ⟨631, 1169, 1088, 610, 582⟩, ⟨-17, 480, 171, 475, 275⟩, ⟨-77, 630, -153, 326, -169⟩, ⟨-278, 39, -596, -80, -285⟩, ⟨-705, -213, -1171, -36, -870⟩, ⟨-1023, -242, -1698, -36, -918⟩, ⟨67, 637, 57, 323, 69⟩⟩,
  ⟨⟨480, 435, 831, 361, 236⟩, ⟨-32, -336, -179, -397, -288⟩, ⟨-436, -912, -794, -570, -397⟩, ⟨-295, -489, -617, -342, -420⟩, ⟨323, 490, 703, 559, 242⟩, ⟨756, 1419, 1361, 904, 574⟩, ⟨-758, -1401, -1071, -625, -454⟩, ⟨-1036, -1804, -1638, -963, -775⟩, ⟨-441, -756, -767, -467, -325⟩⟩,
  ⟨⟨-788, -622, -1134, -251, -538⟩, ⟨3875, 7858, 6846, 4488, 1599⟩, ⟨-257, 936, -1017, 142, -1074⟩, ⟨-1934, -4767, -2830, -2326, -439⟩, ⟨1019, 1585, 1542, 353, -210⟩, ⟨2037, 1725, 3917, 854, 1423⟩, ⟨577, -498, 1236, 16, 1226⟩, ⟨1972, 1040, 3324, 578, 1543⟩, ⟨-236, -863, -512, -455, -451⟩⟩,
  ⟨⟨78328, 68303, 134455, 45573, 78152⟩, ⟨31024, -21369, 30861, -23316, 36710⟩, ⟨45311, -1079, 81650, 965, 48909⟩, ⟨-91241, -77878, -169906, -58867, -60475⟩, ⟨-33590, 16080, -42154, 21552, 12189⟩, ⟨-63047, -6609, -117445, -4693, -52098⟩, ⟨383, 17151, 11990, 19096, -3033⟩, ⟨-10801, 22069, -14801, 13332, -35304⟩, ⟨6335, 2239, 17453, 1057, 1679⟩⟩,
  ⟨⟨-69209, -165146, -109026, -87958, 67392⟩, ⟨-70089, -158629, -172415, -116078, -3072⟩, ⟨45790, -21952, 89666, -8168, 75315⟩, ⟨-32067, 93772, -81152, 36935, 64481⟩, ⟨342123, 795521, 610908, 443133, 346224⟩, ⟨-43137, 71241, -111770, 12461, -72772⟩, ⟨37054, 101250, 100685, 60319, 59066⟩, ⟨80248, 217062, 166731, 98158, -46158⟩, ⟨-57297, -127609, -43047, -54284, -67320⟩⟩,
  ⟨⟨-2567095, -4589229, -3849033, -2106518, -947057⟩, ⟨-1540755, -2505385, -1945584, -875888, -434590⟩, ⟨-199909, -238109, -201626, -63145, -63449⟩, ⟨-2381279, -4509339, -3182204, -1761368, -501122⟩, ⟨-905484, -1604671, -678127, -180549, 11616⟩, ⟨-93701, -143291, -56912, -54695, -98580⟩, ⟨-346355, -582815, -262953, -39954, 54573⟩, ⟨-112988, -74512, -50184, 31397, -39025⟩, ⟨16379, 55254, 36740, 23172, 24982⟩⟩
]
private def b01_s2 : List (V4 T5) := [
  ⟨⟨472, 741, 242, -53, -96⟩, ⟨-1603, -2857, -2159, -1148, -421⟩, ⟨533, 866, 557, 251, 94⟩, ⟨-234, -399, -13, 142, 157⟩⟩,
  ⟨⟨-465, -805, -542, -276, -80⟩, ⟨-28, -92, -222, -234, -124⟩, ⟨540, 1056, 913, 588, 199⟩, ⟨2447, 4309, 2948, 1448, 416⟩⟩,
  ⟨⟨-4873, -8308, -5132, -2112, -490⟩, ⟨-1603, -2708, -1642, -680, -152⟩, ⟨-2331, -3791, -1863, -456, 26⟩, ⟨-590, -891, -281, 80, 76⟩⟩
]
private def b01_su : List (V6 T6) := [
  ⟨⟨143, 100, -24, 0, 591, 1043⟩, ⟨346, 365, 886, 139, 854, 873⟩, ⟨-173, -1095, -20, -906, -72, -211⟩, ⟨-188, -879, -469, 787, 683, -20⟩, ⟨288, -239, -292, 1228, 586, -134⟩, ⟨-642, -292, -1440, 459, -132, 367⟩⟩,
  ⟨⟨5, -427, 39, 187, 563, 517⟩, ⟨969, 1461, 1543, 1538, 1373, 1037⟩, ⟨857, 1066, 1468, 849, 825, 302⟩, ⟨-62, -110, -44, 423, 202, 435⟩, ⟨410, 250, 535, 702, 534, 713⟩, ⟨1907, 4186, 2529, 2547, 1085, 1026⟩⟩,
  ⟨⟨-2783, 21832, -23083, -6931, -39317, -53200⟩, ⟨17437, 66809, -13924, 16284, -38365, -53722⟩, ⟨-81520, -124457, -145412, -93144, -70461, -52319⟩, ⟨-16823, -40813, -20295, -62613, -3832, 27563⟩, ⟨41931, 82035, 75329, -7415, 40189, 60483⟩, ⟨34695, 24224, 60221, 23974, 49178, 56163⟩⟩,
  ⟨⟨12745, 19515, -35226, 34165, 43876, 106685⟩, ⟨-161793, -361706, -208262, -205214, -63006, -29761⟩, ⟨-66923, -170436, -75733, -106495, -57615, -28573⟩, ⟨104805, 158474, 160229, 177546, 193085, 53006⟩, ⟨-82673, -149831, -168813, 2936, 38612, -21748⟩, ⟨74604, 231633, 53103, 169632, 119456, 97780⟩⟩,
  ⟨⟨86110, 119475, 242255, 83660, 106742, -48312⟩, ⟨-203914, -356635, -479441, -185228, -25920, 166943⟩, ⟨68895, 99332, 122685, 89429, 156240, 41467⟩, ⟨-231211, -452419, -433990, -230153, -246877, 36965⟩, ⟨67116, -64623, 170549, 244455, 260233, 292265⟩, ⟨28841, -7275, 27335, 106902, -2164, 94472⟩⟩,
  ⟨⟨-31845, -223592, -88663, -89122, -18858, 12281⟩, ⟨-62109, -311533, -213724, -120570, -22616, 73293⟩, ⟨151528, 157985, 188867, 151463, 99750, 81043⟩, ⟨293442, 658277, 478381, 410978, 250745, 96555⟩, ⟨546020, 1107546, 914707, 715552, 475660, 190163⟩, ⟨-151452, -168322, -162973, -136416, -73507, -98706⟩⟩,
  ⟨⟨-2172207, -4138708, -3549084, -2252434, -956737, -87089⟩, ⟨-492127, -853157, -418531, -47524, 237188, 135900⟩, ⟨78707, 84637, 143437, 60255, 46446, -18996⟩, ⟨-886778, -1521453, -707631, -88055, 221969, 38987⟩, ⟨-189321, -242912, -13318, 82538, -51359, -113530⟩, ⟨-14071, 134682, 26171, 73576, -10470, 50830⟩⟩
]
private def b01_sv : List (V6 T6) := [
  ⟨⟨-134, -48, -264, -478, -211, -48⟩, ⟨108, 1419, -505, 280, 234, 1164⟩, ⟨21, -167, 350, -233, -543, -864⟩, ⟨432, -718, 1204, -468, 52, -1691⟩, ⟨-89, 209, -385, -80, -282, 165⟩, ⟨73, 910, -390, 95, 187, 273⟩⟩,
  ⟨⟨-128, -513, -167, 377, -357, 370⟩, ⟨-169, 612, 279, 1222, -1318, 425⟩, ⟨-135, -539, -337, 329, -87, 899⟩, ⟨-574, -2620, -885, -1165, -627, -164⟩, ⟨1394, 1701, 2422, 962, 1275, 259⟩, ⟨136, 343, 1602, -299, -451, -774⟩⟩,
  ⟨⟨814, 16075, 5978, -9539, -4462, -20394⟩, ⟨1249, -9908, 2064, -19605, 17615, -23467⟩, ⟨3199, 16034, 5522, -22492, -791, -28325⟩, ⟨-35864, -29394, -75852, -52356, -10396, 658⟩, ⟨-12067, 5979, -30064, -499, -14073, -1499⟩, ⟨21906, 46401, 8650, 41704, 31020, 18918⟩⟩,
  ⟨⟨-81899, -161004, -149573, -58168, 31771, 29179⟩, ⟨168234, 241622, 304130, 201559, 209889, 4418⟩, ⟨-13427, -15278, -18128, 58721, 120415, 68079⟩, ⟨-13333, 79695, -52914, 51853, 33022, 85320⟩, ⟨-24865, -54134, -19243, 1269, 2516, -19555⟩, ⟨48038, 48784, 69251, 91651, 46823, 26049⟩⟩,
  ⟨⟨-77490, -74683, -108438, -64606, -48985, -42687⟩, ⟨-130881, -202293, -193565, -136600, -103895, -82527⟩, ⟨54789, 119901, 75654, 12960, 108717, -27881⟩, ⟨220659, 479597, 300318, 208961, 284407, 81123⟩, ⟨153187, 349992, 199698, 188513, 133492, 31558⟩, ⟨299397, 604726, 440063, 347724, 189213, 35498⟩⟩,
  ⟨⟨-726501, -1442265, -1205701, -890363, -549013, -179151⟩, ⟨-352619, -600509, -481264, -235400, -198135, -32017⟩, ⟨411627, 843247, 859824, 624072, 270077, 98762⟩, ⟨-105496, -273138, -153855, -255706, -251114, -73367⟩, ⟨-41334, -114445, -126624, -151515, -115893, -16340⟩, ⟨-199548, -337640, -243781, -242196, -106344, -94181⟩⟩,
  ⟨⟨-687197, -1246096, -966600, -615511, -230566, -111106⟩, ⟨-306412, -654995, -396573, -364385, -91904, -165001⟩, ⟨-1250712, -2286307, -1842602, -1205163, -515795, -192905⟩, ⟨-167949, -39660, -52667, 139062, 104925, 67672⟩, ⟨-208024, -268752, -229957, -38749, -41074, -2919⟩, ⟨49664, 104477, 23117, 76404, -22870, 25592⟩⟩
]
private def b01_s4 : List (V4 T6) := [
  ⟨⟨-221, -142, -1004, 138, 426, 932⟩, ⟨641, 1135, 1342, 906, 1081, 179⟩, ⟨768, 764, 1691, 1154, 1271, -3⟩, ⟨-554, -1198, -837, -533, -616, -817⟩⟩,
  ⟨⟨4285, 7627, 8235, 3925, 1423, -1226⟩, ⟨4988, 9975, 6335, 5284, 1709, 1732⟩, ⟨-5733, -9476, -10062, -7989, -6541, -1819⟩, ⟨-4936, -9499, -7230, -6811, -3649, -562⟩⟩,
  ⟨⟨-88771, -198145, -31482, -216718, 7169, -72626⟩, ⟨382214, 770131, 529300, 363946, 383027, 248640⟩, ⟨-76231, -70534, -222236, 14412, -83280, -30790⟩, ⟨382767, 713834, 548719, 487716, 233148, 115698⟩⟩,
  ⟨⟨-1012650, -1955339, -1637773, -1077436, -471946, -111627⟩, ⟨-97022, -185790, -45033, 95050, 172807, 47215⟩, ⟨-677916, -1148873, -743530, -353149, -142949, -39366⟩, ⟨-378185, -558345, -412550, -278903, -295726, -60057⟩⟩
]
private def b01_s5 : List (V9 T6) := [
  ⟨⟨-165, -34, -130, 278, 541, 215⟩, ⟨-559, 261, -338, 160, 78, -197⟩, ⟨-86, 209, 92, -20, 33, -212⟩, ⟨-332, 147, -226, 433, 559, 347⟩, ⟨-882, -812, -394, -289, 37, -741⟩, ⟨7, 759, 398, 250, -50, -252⟩, ⟨549, 975, 999, 926, 610, 515⟩, ⟨-974, -657, -594, -587, -936, -548⟩, ⟨-300, -325, -485, -119, -339, 316⟩⟩,
  ⟨⟨93, 86, 133, 52, 140, 49⟩, ⟨197, 254, 181, 268, 382, 296⟩, ⟨1056, 2009, 1732, 1367, 853, 397⟩, ⟨146, 294, 310, 97, -120, -137⟩, ⟨161, 201, 200, 58, -15, 2⟩, ⟨-236, -577, -626, -517, -317, -116⟩, ⟨-523, -927, -829, -723, -666, -274⟩, ⟨-758, -1466, -1164, -1023, -814, -395⟩, ⟨-123, -286, -117, -195, -129, -145⟩⟩,
  ⟨⟨-646, -1645, -1211, -419, 124, 182⟩, ⟨283, 402, 588, 1019, 1306, 516⟩, ⟨-635, -814, -903, -381, -321, -259⟩, ⟨-17, -562, 193, 715, 1093, 815⟩, ⟨-282, -1356, -693, 301, 832, 817⟩, ⟨-835, -2165, -1008, -1109, 13, -441⟩, ⟨22, -272, 120, 191, 136, 28⟩, ⟨-576, -1233, -784, -430, 451, -201⟩, ⟨888, 2090, 1124, 1212, 889, 382⟩⟩,
  ⟨⟨206, 364, 351, 487, 663, 378⟩, ⟨-1153, -2097, -1954, -1007, -203, 182⟩, ⟨779, 1300, 1514, 1066, 914, 337⟩, ⟨-111, 73, -312, 35, 180, 37⟩, ⟨-216, -137, 25, 200, 529, -106⟩, ⟨-1323, -2073, -2392, -1432, -1053, -286⟩, ⟨917, 1803, 1509, 1022, 535, 158⟩, ⟨825, 1925, 1511, 1003, 123, 27⟩, ⟨242, 439, 605, 354, 110, 75⟩⟩,
  ⟨⟨-1695, -2714, -2680, -2079, -1131, -417⟩, ⟨1728, 4947, 3624, 2101, -28, -596⟩, ⟨627, 934, 1038, -19, 12, -273⟩, ⟨-1089, -451, -1212, -632, -491, -535⟩, ⟨279, 2065, 1228, -1126, -1680, -2563⟩, ⟨-1218, -612, -1874, -1131, -1613, -462⟩, ⟨627, 1504, 982, 757, 552, 280⟩, ⟨550, 2683, 1236, 838, -725, -90⟩, ⟨-612, -1175, -748, -637, -719, -4⟩⟩,
  ⟨⟨-23799, -88862, -46835, -13286, 12798, 38083⟩, ⟨60469, 23412, 92599, 116257, 112485, 99459⟩, ⟨107648, 177524, 153058, 134069, 73976, 56735⟩, ⟨21543, -4668, 53727, 95069, 59096, 74628⟩, ⟨-83374, -237341, -158632, -31572, 2366, 109048⟩, ⟨103380, 152417, 159203, 135207, 89702, 67028⟩, ⟨7857, -17991, 28468, 3048, -2204, -4352⟩, ⟨108083, 110555, 173926, 138338, 97010, 69656⟩, ⟨31250, 26855, 54324, 18877, 16398, -9505⟩⟩,
  ⟨⟨-69053, -128074, -88493, 55883, 123567, 79314⟩, ⟨-27143, -15195, -28755, 73866, 131595, 57606⟩, ⟨26927, 123278, 64915, 95341, 55589, 15258⟩, ⟨-149559, -314038, -224310, -39756, 72238, 123636⟩, ⟨237426, 459070, 464597, 494120, 339784, 200045⟩, ⟨131517, 195089, 219857, 112008, 88722, 12140⟩, ⟨58570, 64170, 148273, 129393, 77735, 62728⟩, ⟨-28016, -58496, 42549, -31915, -50171, -45794⟩, ⟨53560, 126672, 71495, 83154, 25167, 57297⟩⟩,
  ⟨⟨-471862, -816876, -647283, -487476, -328574, -138668⟩, ⟨-364104, -720545, -524094, -433643, -305980, -115464⟩, ⟨59186, 117155, 82565, 86479, 30832, 53244⟩, ⟨-619164, -1171596, -900466, -721188, -472068, -209291⟩, ⟨-274746, -454477, -371678, -289191, -267138, -43901⟩, ⟨107488, 123330, 110074, 61822, 14032, 57803⟩, ⟨-179631, -283349, -271936, -191727, -133014, -52451⟩, ⟨-22319, -149292, -119992, -112025, -69268, 8805⟩, ⟨-12896, -87179, -12568, -63401, -30676, -52445⟩⟩,
  ⟨⟨-586851, -1097009, -961177, -711771, -406564, -138362⟩, ⟨-412560, -683118, -541427, -375763, -267892, -121669⟩, ⟨-4802, 11828, 623, -5428, -21172, -13582⟩, ⟨517669, 1095692, 958123, 738180, 365488, 141441⟩, ⟨191857, 442461, 353325, 150937, -23243, -44660⟩, ⟨82439, 206835, 142044, 101535, 12734, 48828⟩, ⟨-4379, -32219, -52067, -74162, -47021, -5173⟩, ⟨-26879, 1478, 3125, -6550, -65501, -1191⟩, ⟨-107272, -216533, -144369, -113732, -89632, -24744⟩⟩
]
private def b01_s6 : List (V4 T5) := [
  ⟨⟨54, 257, -446, -857, -429⟩, ⟨488, 531, -166, -390, -240⟩, ⟨279, -267, -1051, -1089, -496⟩, ⟨1731, 2473, 706, -263, -292⟩⟩,
  ⟨⟨-637, -673, -76, 233, 229⟩, ⟨1587, 2693, 2631, 1618, 807⟩, ⟨-613, -495, -122, 139, 96⟩, ⟨-173, -29, 105, 276, -21⟩⟩,
  ⟨⟨-592604, -802276, 10742, 306028, 229855⟩, ⟨-302769, -352962, 32597, 153015, 57720⟩, ⟨100484, 619031, 1335544, 1169570, 552299⟩, ⟨470102, 1087289, 1470139, 1066140, 524638⟩⟩,
  ⟨⟨-5834581, -10060118, -6524467, -2884516, -773521⟩, ⟨-1528802, -2611942, -1506665, -605019, -31258⟩, ⟨-2817150, -4795865, -2667138, -920808, -77134⟩, ⟨-844201, -1426328, -915783, -317297, -140020⟩⟩
]
private def h01_0 : T11 := ⟨-895105764320977386, -14224358847957192, -9576990188109426, -2714570912015472, -1694142971911848, -1577448220544688, -3489162279913629, -2147749531785756, -1605901184149614, 420992039144964, -1053043605795825⟩
private def h01_r : List (ℕ × ℕ × T11) := [
  (0, 1, ⟨1346588649979454, -10536096514047504, -17715905003344458, -11671521823538784, -7026466247821320, -3915904264241760, 5119565715262407, 4463972653439112, -616747075999542, -785517387047352, 7816289854851⟩),
  (0, 2, ⟨-14124526538584900, -3187772164797624, 5391921560228028, 875667504184176, -603419813480976, -1698403544587344, -3894554082463722, -4254698153354532, -1205749810184364, 467078229844668, -844496718657234⟩),
  (0, 3, ⟨4843894299004942, 3655274124529272, -538408210112994, -1407746893610736, -842153686927176, -1416916405044144, 1396555044495147, 721470882382980, -186706217697222, -368786249783388, 29717378827191⟩),
  (0, 4, ⟨-4493137321195498, -3476299402262832, -2629386241353546, -668301984595872, -1359048016412712, -616929374440224, -1193795121541401, -1056877850474088, -306203342537454, 121707180853848, -92458282167453⟩),
  (1, 0, ⟨-31923761492676090, -44095909157743560, -24051771176201826, -22529563644891888, -11034575255280360, -11204327594941872, -7194417476792181, -8008586811749532, -3546428287283742, -509467954825980, -540989974008105⟩),
  (1, 1, ⟨-4408384467633942, -32063516835855600, -40228151682422142, -29112285572422560, -17789519500676952, -12268628696860896, -739903614647931, -811309124558760, -3430923433352850, -1165912210175208, 407534229246969⟩),
  (1, 2, ⟨-15945590697784932, -13218764019712560, 1368889821161316, -3105047213625504, -3729998976843792, -5248912161374880, -7146286748586918, -5910045447671208, -2074870704825228, 325755079204632, -845179202098110⟩),
  (1, 3, ⟨4027968081751980, 1088089201770912, -4926462674054220, -3800768382651072, -4925426441495760, -2473497124257024, -751864984947294, 678357852105168, -915777807617244, -313950279257520, 89155520772522⟩),
  (1, 4, ⟨-2713433700533418, -3508869411006840, 491049719536638, -330570660270864, 117107495966040, -539762334921168, -702419697547461, -878467015845444, 34024665775698, 151574564459676, -78304599003705⟩),
  (2, 0, ⟨-12639362274119706, -20667963092426472, -17068559637358818, -12038264413180464, -7052997717029736, -3720066569820528, -3832268508761013, -2929898793494796, -895412769312126, -17078126048364, -149628316092009⟩),
  (2, 1, ⟨-5712987564287166, -19158715180110312, -20763520673674710, -15277119783180720, -8306778064388088, -5885159977998192, -1638166935947031, -1561229292663948, -780582300372042, 239289838030740, 239936436226029⟩),
  (2, 2, ⟨-9695476426900470, -11235270493595568, -2783904240539910, -1522325738913312, -2320341110153304, -2473493321123232, -3911081755367919, -1709121871383528, 82783781051214, 586432861445976, -382225140146187⟩),
  (2, 3, ⟨2160638684521176, 1236438329117232, -717673726661232, -489925844448096, 374271789769440, 905354023826592, 1564541720732616, 1276741210227624, 375516103580232, 275780257175784, 138065725050024⟩),
  (2, 4, ⟨-963995918659308, -1102101946893240, -608518807944060, 52483794827760, -208221715088304, 267101773182000, -427033626643254, -99118256639076, -82528716254052, 100863161213436, -9363516685134⟩),
  (3, 0, ⟨-2809423257712692, -493336307181360, -1712509164067332, 348540447928800, 1700117190789936, 842531892293088, 254519729927286, 38400600154008, 176051956299012, 424986264871896, -20524300929138⟩),
  (3, 1, ⟨-1810109708449640, -371158354194672, -4136350208624088, -3414447410885280, -1591145075768736, -1887929511302496, -728235860024412, -188964127043688, -333851264492280, 73186920615768, -188557910452428⟩),
  (3, 2, ⟨-2487439955818142, -1721576197627920, 1003993291747770, 809780123252256, 1235889319931784, 744175913956896, 149856724318353, 53172753558600, 587796010727958, 262148898388872, -101514825167691⟩),
  (3, 3, ⟨555131274931808, 1713062141389104, 610328089544904, 735180210663072, 1152690882440448, 1015207436160864, 876444486715284, 533991227736840, 320071140158112, 163575794524104, 53804721971364⟩),
  (3, 4, ⟨-840909671245250, -1753665784402752, -1300756139854482, -998162194975872, -527544780993672, -431710128818304, -197682693799821, -218761628972256, -25851167700150, -12573395493600, -8716621186785⟩),
  (4, 0, ⟨-1517286762556146, -3622922079785760, -662172954151002, -572026931520960, -353306937396936, -827272415703744, -761778696798561, -453175996840560, -313034754020166, -838690359792, -8244423625029⟩),
  (4, 1, ⟨1570117373006820, 1933061755068408, 693360238358676, 336528809112336, -252093348411504, -303247896167472, 425815578884850, 202581990776964, 110684434194060, 40966648877220, 146442335419002⟩),
  (4, 2, ⟨-1994004251719086, -2917740794554032, -1396562181667542, -1051644919236768, -1089680963526840, -644716029823008, -455025564838359, -484217457628584, -79263297182874, 82354137845016, -16264997202003⟩),
  (4, 3, ⟨393797766142854, 570276680981832, 355449194413854, 78584073694704, 40021646434584, -69386820940752, 125778774411723, 42940559588892, -26238903288222, 16783740316284, 49961362349079⟩),
  (4, 4, ⟨-876462660673488, -2083914978697200, -1565608835842992, -1281588462398496, -997357110549312, -666409823936928, -409196940552504, -247958369767944, -98951620792560, -4464687550536, 1148115015912⟩)
]


-- ============================================================================
-- Section 7: Unified 1D and 3D certificate evaluators and decision proofs
-- ============================================================================

private def fScaled {R : Type*} [CommRing R] (p1 p2 : Bool) (t w1 w2 : R) : R :=
  let g1 := if p1 then beta1.evalCheb w1 else beta0.evalCheb w1
  let g2 := if p2 then beta1.evalCheb w2 else beta0.evalCheb w2
  (65536000 : R) * (g1 * g2) +
  (3411456 : R) * (
    leg256 0 t * sumFac p1 p2 w1 w2 A_fac_0 +
    leg256 1 t * sumFac p1 p2 w1 w2 A_fac_1 +
    leg256 2 t * sumFac p1 p2 w1 w2 A_fac_2 +
    leg256 3 t * sumFac p1 p2 w1 w2 A_fac_3 +
    leg256 4 t * sumFac p1 p2 w1 w2 A_fac_4 +
    leg256 5 t * sumFac p1 p2 w1 w2 A_fac_5 +
    leg256 6 t * sumFac p1 p2 w1 w2 A_fac_6 +
    leg256 7 t * sumFac p1 p2 w1 w2 A_fac_7 +
    leg256 8 t * sumFac p1 p2 w1 w2 A_fac_8 +
    leg256 9 t * sumFac p1 p2 w1 w2 A_fac_9 +
    leg256 10 t * sumFac p1 p2 w1 w2 A_fac_10)

private lemma fScaled_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p1 p2 : Bool) (t w1 w2 : R) :
    φ (fScaled p1 p2 t w1 w2) = fScaled p1 p2 (φ t) (φ w1) (φ w2) := by
  unfold fScaled
  cases p1 <;> cases p2 <;> simp [V5.evalCheb_map, leg256_map, sumFac_map, map_ofNat]

private lemma fScaled_symm {R : Type*} [CommRing R] (p : Bool) (t w1 w2 : R) :
    fScaled p p t w2 w1 = fScaled p p t w1 w2 := by
  unfold fScaled
  simp only [sumFac_symm]
  ring

private lemma natDegree_fScaled_t (p1 p2 : Bool) (w1 w2 : ℝ) :
    (fScaled p1 p2 Polynomial.X (Polynomial.C w1) (Polynomial.C w2)).natDegree ≤ 10 := by
  unfold fScaled
  have hC : ∀ (a : ℝ), (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
  have hg1 : (if p1 then beta1.evalCheb (Polynomial.C w1) else beta0.evalCheb (Polynomial.C w1)).natDegree ≤ 0 := by
    cases p1 <;> exact le_trans (V5.natDegree_evalCheb_le _ (hC w1)) (by omega)
  have hg2 : (if p2 then beta1.evalCheb (Polynomial.C w2) else beta0.evalCheb (Polynomial.C w2)).natDegree ≤ 0 := by
    cases p2 <;> exact le_trans (V5.natDegree_evalCheb_le _ (hC w2)) (by omega)
  have hterm : ∀ (k : ℕ) (l : List (V5 ℤ × V5 ℤ)),
      (leg256 k Polynomial.X * sumFac p1 p2 (Polynomial.C w1) (Polynomial.C w2) l).natDegree ≤ 10 := by
    intro k l
    have h1 := natDegree_leg256_le k Polynomial.X (by simp)
    have h2 := natDegree_sumFac_le p1 p2 (hC w1) (hC w2) l
    exact le_trans (natDegree_mul_le_of h1 h2) (by omega)
  refine natDegree_add_le_of ?_ ?_
  · have := natDegree_mul_le_of (show ((65536000 : Polynomial ℝ)).natDegree ≤ 0 by
        change (Polynomial.C (65536000 : ℝ)).natDegree ≤ 0; simp) (natDegree_mul_le_of hg1 hg2)
    omega
  · have h3411 : (3411456 : Polynomial ℝ).natDegree ≤ 0 := by
      change (Polynomial.C (3411456 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_const_mul_le h3411 ?_
    exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of
      (hterm 0 _) (hterm 1 _)) (hterm 2 _)) (hterm 3 _)) (hterm 4 _)) (hterm 5 _))
      (hterm 6 _)) (hterm 7 _)) (hterm 8 _)) (hterm 9 _)) (hterm 10 _)

private lemma natDegree_fScaled_w1 (p1 p2 : Bool) (t w2 : ℝ) :
    (fScaled p1 p2 (Polynomial.C t) Polynomial.X (Polynomial.C w2)).natDegree ≤ 4 := by
  unfold fScaled
  have hC : ∀ (a : ℝ), (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
  have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
  have hg1 : (if p1 then beta1.evalCheb (Polynomial.X : Polynomial ℝ) else beta0.evalCheb Polynomial.X).natDegree ≤ 4 := by
    cases p1 <;> exact le_trans (V5.natDegree_evalCheb_le _ hX) (by omega)
  have hg2 : (if p2 then beta1.evalCheb (Polynomial.C w2) else beta0.evalCheb (Polynomial.C w2)).natDegree ≤ 0 := by
    cases p2 <;> exact le_trans (V5.natDegree_evalCheb_le _ (hC w2)) (by omega)
  have hlegC : ∀ (k : ℕ), (leg256 k (Polynomial.C t)).natDegree ≤ 0 := by
    intro k; rw [← leg256_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
  have hterm : ∀ (k : ℕ) (l : List (V5 ℤ × V5 ℤ)),
      (leg256 k (Polynomial.C t) * sumFac p1 p2 Polynomial.X (Polynomial.C w2) l).natDegree ≤ 4 := by
    intro k l
    exact le_trans (natDegree_mul_le_of (hlegC k) (natDegree_sumFac_le p1 p2 hX (hC w2) l)) (by omega)
  refine natDegree_add_le_of ?_ ?_
  · have := natDegree_mul_le_of (show ((65536000 : Polynomial ℝ)).natDegree ≤ 0 by
        change (Polynomial.C (65536000 : ℝ)).natDegree ≤ 0; simp) (natDegree_mul_le_of hg1 hg2)
    omega
  · have h3411 : (3411456 : Polynomial ℝ).natDegree ≤ 0 := by
      change (Polynomial.C (3411456 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_const_mul_le h3411 ?_
    exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of
      (hterm 0 _) (hterm 1 _)) (hterm 2 _)) (hterm 3 _)) (hterm 4 _)) (hterm 5 _))
      (hterm 6 _)) (hterm 7 _)) (hterm 8 _)) (hterm 9 _)) (hterm 10 _)

private lemma natDegree_fScaled_w2 (p1 p2 : Bool) (t w1 : ℝ) :
    (fScaled p1 p2 (Polynomial.C t) (Polynomial.C w1) Polynomial.X).natDegree ≤ 4 := by
  unfold fScaled
  have hC : ∀ (a : ℝ), (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
  have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
  have hg1 : (if p1 then beta1.evalCheb (Polynomial.C w1) else beta0.evalCheb (Polynomial.C w1)).natDegree ≤ 0 := by
    cases p1 <;> exact le_trans (V5.natDegree_evalCheb_le _ (hC w1)) (by omega)
  have hg2 : (if p2 then beta1.evalCheb (Polynomial.X : Polynomial ℝ) else beta0.evalCheb Polynomial.X).natDegree ≤ 4 := by
    cases p2 <;> exact le_trans (V5.natDegree_evalCheb_le _ hX) (by omega)
  have hlegC : ∀ (k : ℕ), (leg256 k (Polynomial.C t)).natDegree ≤ 0 := by
    intro k; rw [← leg256_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
  have hterm : ∀ (k : ℕ) (l : List (V5 ℤ × V5 ℤ)),
      (leg256 k (Polynomial.C t) * sumFac p1 p2 (Polynomial.C w1) Polynomial.X l).natDegree ≤ 4 := by
    intro k l
    exact le_trans (natDegree_mul_le_of (hlegC k) (natDegree_sumFac_le p1 p2 (hC w1) hX l)) (by omega)
  refine natDegree_add_le_of ?_ ?_
  · have := natDegree_mul_le_of (show ((65536000 : Polynomial ℝ)).natDegree ≤ 0 by
        change (Polynomial.C (65536000 : ℝ)).natDegree ≤ 0; simp) (natDegree_mul_le_of hg1 hg2)
    omega
  · have h3411 : (3411456 : Polynomial ℝ).natDegree ≤ 0 := by
      change (Polynomial.C (3411456 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_const_mul_le h3411 ?_
    exact natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of
      (hterm 0 _) (hterm 1 _)) (hterm 2 _)) (hterm 3 _)) (hterm 4 _)) (hterm 5 _))
      (hterm 6 _)) (hterm 7 _)) (hterm 8 _)) (hterm 9 _)) (hterm 10 _)

-- Generic symmetric 3D block bundle
private structure SymBlockData where
  piece : Bool
  c0 : ℤ
  c1 : ℤ
  s1p : List (V6 T5)
  s1m : List (V3 T5)
  s2p : List (V3 T5)
  s2m : List T5
  s4p : List (V3 T6)
  s4m : List T6
  s5p : List (V6 T6)
  s5m : List (V3 T6)
  s6p : List (V3 T5)
  s6m : List T5
  edge : List (V6 T6)
  h0 : T11
  hr : List (ℕ × ℕ × T11)

private structure SymSlice (R : Type*) where
  t : R
  l0 : R
  l1 : R
  l2 : R
  l3 : R
  l4 : R
  l5 : R
  l6 : R
  l7 : R
  l8 : R
  l9 : R
  l10 : R
  s1p : List (V6 R)
  s1m : List (V3 R)
  s2p : List (V3 R)
  s2m : List R
  s4p : List (V3 R)
  s4m : List R
  s5p : List (V6 R)
  s5m : List (V3 R)
  s6p : List (V3 R)
  s6m : List R
  edge : List (V6 R)
  h0 : R
  hr : List (ℕ × ℕ × R)

private def prepSymSlice {R : Type*} [CommRing R] (B : SymBlockData) (t : R) : SymSlice R :=
  let t0 := cheb 0 t; let t1 := cheb 1 t; let t2 := cheb 2 t; let t3 := cheb 3 t
  let t4 := cheb 4 t; let t5 := cheb 5 t; let t6 := cheb 6 t; let t7 := cheb 7 t
  let t8 := cheb 8 t; let t9 := cheb 9 t; let t10 := cheb 10 t
  { t := t
    l0 := leg256 0 t, l1 := leg256 1 t, l2 := leg256 2 t, l3 := leg256 3 t
    l4 := leg256 4 t, l5 := leg256 5 t, l6 := leg256 6 t, l7 := leg256 7 t
    l8 := leg256 8 t, l9 := leg256 9 t, l10 := leg256 10 t
    s1p := B.s1p.map (cV6_5 t0 t1 t2 t3 t4)
    s1m := B.s1m.map (cV3_5 t0 t1 t2 t3 t4)
    s2p := B.s2p.map (cV3_5 t0 t1 t2 t3 t4)
    s2m := B.s2m.map (fun p => p.eval t0 t1 t2 t3 t4)
    s4p := B.s4p.map (cV3_6 t0 t1 t2 t3 t4 t5)
    s4m := B.s4m.map (fun p => p.eval t0 t1 t2 t3 t4 t5)
    s5p := B.s5p.map (cV6_6 t0 t1 t2 t3 t4 t5)
    s5m := B.s5m.map (cV3_6 t0 t1 t2 t3 t4 t5)
    s6p := B.s6p.map (cV3_5 t0 t1 t2 t3 t4)
    s6m := B.s6m.map (fun p => p.eval t0 t1 t2 t3 t4)
    edge := B.edge.map (cV6_6 t0 t1 t2 t3 t4 t5)
    h0 := B.h0.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
    hr := B.hr.map fun e => (e.1, e.2.1, e.2.2.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10) }

private def evalSymSOS {R : Type*} [CommRing R] (c0 c1 : ℤ) (s : SymSlice R) (w1 w2 : R) : R :=
  let u0 := cheb 0 w1; let u1 := cheb 1 w1; let u2 := cheb 2 w1
  let v0 := cheb 0 w2; let v1 := cheb 1 w2; let v2 := cheb 2 w2
  let uvSym2 : V6 R := ⟨u0*v0, u0*v1 + u1*v0, u0*v2 + u2*v0, u1*v1, u1*v2 + u2*v1, u2*v2⟩
  let uvAnt2 : V3 R := ⟨u0*v1 - u1*v0, u0*v2 - u2*v0, u1*v2 - u2*v1⟩
  let uvSym1 : V3 R := ⟨u0*v0, u0*v1 + u1*v0, u1*v1⟩
  let uvAnt1 : R := u0*v1 - u1*v0
  let uvE12 : V6 R := ⟨u0*v0, u0*v1, u0*v2, u1*v0, u1*v1, u1*v2⟩
  let uvE21 : V6 R := ⟨v0*u0, v0*u1, v0*u2, v1*u0, v1*u1, v1*u2⟩
  let s1v := 1 + s.t
  let s2v := (c0 : R) - (c1 : R) * w1 - (c1 : R) * w2 - w1 * w2 - 32 * s.t
  let w1s := 1 - w1 * w1
  let w2s := 1 - w2 * w2
  (873332736 : R) * (
    s1v * (sumSq6 uvSym2 s.s1p + sumSq3 uvAnt2 s.s1m) +
    (w1s * w2s) * (sumSq3 uvSym1 s.s4p + sumSq1 uvAnt1 s.s4m) +
    (sumSq6 uvSym2 s.s5p + sumSq3 uvAnt2 s.s5m) +
    sumSqEdge w1s w2s uvE12 uvE21 s.edge) +
  (27291648 : R) * (
    s2v * (sumSq3 uvSym1 s.s2p + sumSq1 uvAnt1 s.s2m) +
    (s1v * s2v) * (sumSq3 uvSym1 s.s6p + sumSq1 uvAnt1 s.s6m))

private def evalSymH {R : Type*} [CommRing R] (s : SymSlice R) (w1 w2 : R) : R :=
  s.h0 + evalHRestSym (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                      (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) s.hr

private def evalSymF {R : Type*} [CommRing R] (p : Bool) (s : SymSlice R) (w1 w2 : R) : R :=
  let g1 := if p then beta1.evalCheb w1 else beta0.evalCheb w1
  let g2 := if p then beta1.evalCheb w2 else beta0.evalCheb w2
  (65536000 : R) * (g1 * g2) +
  (3411456 : R) * (
    s.l0 * sumFac p p w1 w2 A_fac_0 +
    s.l1 * sumFac p p w1 w2 A_fac_1 +
    s.l2 * sumFac p p w1 w2 A_fac_2 +
    s.l3 * sumFac p p w1 w2 A_fac_3 +
    s.l4 * sumFac p p w1 w2 A_fac_4 +
    s.l5 * sumFac p p w1 w2 A_fac_5 +
    s.l6 * sumFac p p w1 w2 A_fac_6 +
    s.l7 * sumFac p p w1 w2 A_fac_7 +
    s.l8 * sumFac p p w1 w2 A_fac_8 +
    s.l9 * sumFac p p w1 w2 A_fac_9 +
    s.l10 * sumFac p p w1 w2 A_fac_10)

private def evalSymDiff {R : Type*} [CommRing R] (B : SymBlockData) (t w1 w2 : R) : R :=
  evalSymF B.piece (prepSymSlice B t) w1 w2 +
  evalSymSOS B.c0 B.c1 (prepSymSlice B t) w1 w2 -
  evalSymH (prepSymSlice B t) w1 w2

private lemma evalSymF_eq_fScaled {R : Type*} [CommRing R] (B : SymBlockData) (t w1 w2 : R) :
    evalSymF B.piece (prepSymSlice B t) w1 w2 = fScaled B.piece B.piece t w1 w2 := rfl

private lemma evalSymDiff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (B : SymBlockData) (t w1 w2 : R) :
    φ (evalSymDiff B t w1 w2) = evalSymDiff B (φ t) (φ w1) (φ w2) := by
  unfold evalSymDiff evalSymF evalSymSOS evalSymH prepSymSlice
  have h1 : ∀ (l : List (V6 T5)) (a b c d e : R),
      (l.map (cV6_5 a b c d e)).map (V6.map φ) = l.map (cV6_5 (φ a) (φ b) (φ c) (φ d) (φ e)) := by
    intro l a b c d e; induction l with | nil => rfl | cons x xs ih => simp [cV6_5, V6.map, T5.eval_map, ih]
  have h2 : ∀ (l : List (V3 T5)) (a b c d e : R),
      (l.map (cV3_5 a b c d e)).map (V3.map φ) = l.map (cV3_5 (φ a) (φ b) (φ c) (φ d) (φ e)) := by
    intro l a b c d e; induction l with | nil => rfl | cons x xs ih => simp [cV3_5, V3.map, T5.eval_map, ih]
  have h3 : ∀ (l : List T5) (a b c d e : R),
      (l.map fun p => p.eval a b c d e).map φ = l.map fun p => p.eval (φ a) (φ b) (φ c) (φ d) (φ e) := by
    intro l a b c d e; induction l with | nil => rfl | cons x xs ih => simp [T5.eval_map, ih]
  have h4 : ∀ (l : List (V3 T6)) (a b c d e f : R),
      (l.map (cV3_6 a b c d e f)).map (V3.map φ) = l.map (cV3_6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [cV3_6, V3.map, T6.eval_map, ih]
  have h5 : ∀ (l : List T6) (a b c d e f : R),
      (l.map fun p => p.eval a b c d e f).map φ = l.map fun p => p.eval (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [T6.eval_map, ih]
  have h6 : ∀ (l : List (V6 T6)) (a b c d e f : R),
      (l.map (cV6_6 a b c d e f)).map (V6.map φ) = l.map (cV6_6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [cV6_6, V6.map, T6.eval_map, ih]
  have h7 : ∀ (l : List (ℕ × ℕ × T11)) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : R),
      (l.map fun e => (e.1, e.2.1, e.2.2.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10)).map (fun e => (e.1, e.2.1, φ e.2.2)) =
      l.map fun e => (e.1, e.2.1, e.2.2.eval (φ t0) (φ t1) (φ t2) (φ t3) (φ t4) (φ t5) (φ t6) (φ t7) (φ t8) (φ t9) (φ t10)) := by
    intro l t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
    induction l with | nil => rfl | cons x xs ih => simp [T11.eval_map, ih]
  cases B.piece <;>
    simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_add, map_mul, map_ofNat, map_one, map_intCast,
               V5.evalCheb_map, leg256_map, sumFac_map, cheb_map,
               sumSq6_map, sumSq3_map, sumSq1_map, sumSqEdge_map,
               V6.map, V3.map, T11.eval_map, evalHRestSym_map,
               h1, h2, h3, h4, h5, h6, h7]

private lemma evalSymDiff_symm {R : Type*} [CommRing R] (B : SymBlockData) (t w1 w2 : R) :
    evalSymDiff B t w2 w1 = evalSymDiff B t w1 w2 := by
  unfold evalSymDiff
  have hf : evalSymF B.piece (prepSymSlice B t) w2 w1 = evalSymF B.piece (prepSymSlice B t) w1 w2 := by
    rw [evalSymF_eq_fScaled, evalSymF_eq_fScaled, fScaled_symm]
  have hh : evalSymH (prepSymSlice B t) w2 w1 = evalSymH (prepSymSlice B t) w1 w2 := by
    unfold evalSymH; rw [evalHRestSym_symm]
  have hsos : evalSymSOS B.c0 B.c1 (prepSymSlice B t) w2 w1 = evalSymSOS B.c0 B.c1 (prepSymSlice B t) w1 w2 := by
    unfold evalSymSOS
    set s := prepSymSlice B t
    have h1 : (⟨cheb 0 w2 * cheb 0 w1, cheb 0 w2 * cheb 1 w1 + cheb 1 w2 * cheb 0 w1,
                cheb 0 w2 * cheb 2 w1 + cheb 2 w2 * cheb 0 w1, cheb 1 w2 * cheb 1 w1,
                cheb 1 w2 * cheb 2 w1 + cheb 2 w2 * cheb 1 w1, cheb 2 w2 * cheb 2 w1⟩ : V6 R) =
              ⟨cheb 0 w1 * cheb 0 w2, cheb 0 w1 * cheb 1 w2 + cheb 1 w1 * cheb 0 w2,
                cheb 0 w1 * cheb 2 w2 + cheb 2 w1 * cheb 0 w2, cheb 1 w1 * cheb 1 w2,
                cheb 1 w1 * cheb 2 w2 + cheb 2 w1 * cheb 1 w2, cheb 2 w1 * cheb 2 w2⟩ := by
      congr 1 <;> ring
    have h3 : (⟨cheb 0 w2 * cheb 0 w1, cheb 0 w2 * cheb 1 w1 + cheb 1 w2 * cheb 0 w1,
                cheb 1 w2 * cheb 1 w1⟩ : V3 R) =
              ⟨cheb 0 w1 * cheb 0 w2, cheb 0 w1 * cheb 1 w2 + cheb 1 w1 * cheb 0 w2,
                cheb 1 w1 * cheb 1 w2⟩ := by
      congr 1 <;> ring
    have h4a : cheb 0 w2 * cheb 1 w1 - cheb 1 w2 * cheb 0 w1 =
              -(cheb 0 w1 * cheb 1 w2 - cheb 1 w1 * cheb 0 w2) := by ring
    have h4b : cheb 0 w2 * cheb 2 w1 - cheb 2 w2 * cheb 0 w1 =
              -(cheb 0 w1 * cheb 2 w2 - cheb 2 w1 * cheb 0 w2) := by ring
    have h4c : cheb 1 w2 * cheb 2 w1 - cheb 2 w2 * cheb 1 w1 =
              -(cheb 1 w1 * cheb 2 w2 - cheb 2 w1 * cheb 1 w2) := by ring
    dsimp only
    simp only [h1, h3, h4a, h4b, h4c, sumSq3_neg, sumSq1_neg]
    rw [sumSqEdge_symm]
    ring
  rw [hf, hsos, hh]

private lemma evalSymSOS_nonneg (B : SymBlockData) (t w1 w2 : ℝ)
    (ht : -1 ≤ t) (hs2 : 0 ≤ (B.c0 : ℝ) - (B.c1 : ℝ) * w1 - (B.c1 : ℝ) * w2 - w1 * w2 - 32 * t)
    (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1) :
    0 ≤ evalSymSOS B.c0 B.c1 (prepSymSlice B t) w1 w2 := by
  unfold evalSymSOS
  dsimp only
  have hs1 : 0 ≤ 1 + (prepSymSlice B t).t := by simp only [prepSymSlice]; linarith
  have hs2' : 0 ≤ (B.c0 : ℝ) - (B.c1 : ℝ) * w1 - (B.c1 : ℝ) * w2 - w1 * w2 - 32 * (prepSymSlice B t).t := by
    simp only [prepSymSlice]; exact hs2
  have hw1 : 0 ≤ 1 - w1 * w1 := by nlinarith
  have hw2 : 0 ≤ 1 - w2 * w2 := by nlinarith
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
  · refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (sumSqEdge_nonneg hw1 hw2 _ _ _)
    · exact mul_nonneg hs1 (add_nonneg (sumSq6_nonneg _ _) (sumSq3_nonneg _ _))
    · exact mul_nonneg (mul_nonneg hw1 hw2) (add_nonneg (sumSq3_nonneg _ _) (sumSq1_nonneg _ _))
    · exact add_nonneg (sumSq6_nonneg _ _) (sumSq3_nonneg _ _)
  · exact add_nonneg
      (mul_nonneg hs2' (add_nonneg (sumSq3_nonneg _ _) (sumSq1_nonneg _ _)))
      (mul_nonneg (mul_nonneg hs1 hs2') (add_nonneg (sumSq3_nonneg _ _) (sumSq1_nonneg _ _)))

private lemma natDegree_evalSymDiff_t (B : SymBlockData) (w1 w2 : ℝ) :
    (evalSymDiff B Polynomial.X (Polynomial.C w1) (Polynomial.C w2)).natDegree ≤ 10 := by
  unfold evalSymDiff
  rw [evalSymF_eq_fScaled]
  refine natDegree_sub_le_of (natDegree_add_le_of (natDegree_fScaled_t B.piece B.piece w1 w2) ?_) ?_
  · unfold evalSymSOS prepSymSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hC : ∀ a : ℝ, (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT5 : ∀ p : T5, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X)).natDegree ≤ 4 := fun p =>
      T5.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
    have hT6 : ∀ p : T6, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X) (cheb 5 Polynomial.X)).natDegree ≤ 5 := fun p =>
      T6.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
        (le_trans (hch 5) (by omega))
    have huv0 : ∀ (p q : Polynomial ℝ), p.natDegree ≤ 0 → q.natDegree ≤ 0 → (p * q).natDegree ≤ 0 :=
      fun p q hp hq => le_trans (natDegree_mul_le_of hp hq) (by omega)
    have hadd0 : ∀ (p q : Polynomial ℝ), p.natDegree ≤ 0 → q.natDegree ≤ 0 → (p + q).natDegree ≤ 0 :=
      fun p q hp hq => natDegree_add_le_of hp hq
    have hsub0 : ∀ (p q : Polynomial ℝ), p.natDegree ≤ 0 → q.natDegree ≤ 0 → (p - q).natDegree ≤ 0 :=
      fun p q hp hq => natDegree_sub_le_of hp hq
    have hs1v : (1 + (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
      natDegree_add_le_of (by simp) hX
    have hs2v : ((B.c0 : Polynomial ℝ) - (B.c1 : Polynomial ℝ) * Polynomial.C w1 -
        (B.c1 : Polynomial ℝ) * Polynomial.C w2 - Polynomial.C w1 * Polynomial.C w2 -
        32 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := by
      have hc0 : ((B.c0 : Polynomial ℝ)).natDegree ≤ 1 := by
        change (Polynomial.C (B.c0 : ℝ)).natDegree ≤ 1; simp
      have h1 : ((B.c1 : Polynomial ℝ) * Polynomial.C w1).natDegree ≤ 1 :=
        natDegree_intCast_mul_le _ _ _ (le_trans (hC w1) (by omega))
      have h2 : ((B.c1 : Polynomial ℝ) * Polynomial.C w2).natDegree ≤ 1 :=
        natDegree_intCast_mul_le _ _ _ (le_trans (hC w2) (by omega))
      have h3 : (Polynomial.C w1 * Polynomial.C w2).natDegree ≤ 1 :=
        le_trans (huv0 _ _ (hC w1) (hC w2)) (by omega)
      have h4 : (32 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
        natDegree_ofNat_mul_le 32 hX
      exact natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of hc0 h1) h2) h3) h4
    have hw1s : (1 - Polynomial.C w1 * Polynomial.C w1).natDegree ≤ 0 :=
      hsub0 _ _ (by simp) (huv0 _ _ (hC w1) (hC w1))
    have hw2s : (1 - Polynomial.C w2 * Polynomial.C w2).natDegree ≤ 0 :=
      hsub0 _ _ (by simp) (huv0 _ _ (hC w2) (hC w2))
    have hcA : (873332736 : Polynomial ℝ).natDegree ≤ 0 := by
      change (Polynomial.C (873332736 : ℝ)).natDegree ≤ 0; simp
    have hcB : (27291648 : Polynomial ℝ).natDegree ≤ 0 := by
      change (Polynomial.C (27291648 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_add_le_of ?_ ?_
    · refine natDegree_const_mul_le hcA ?_
      refine natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of ?_ ?_) ?_) ?_
      · refine le_trans (natDegree_mul_le_of (b := 8) hs1v (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq6_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 0 _)), huv0 _ _ (hchC 1 _) (hchC 1 _),
              hadd0 _ _ (huv0 _ _ (hchC 1 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 1 _)), huv0 _ _ (hchC 2 _) (hchC 2 _)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq3_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact ⟨hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 0 _)),
              hsub0 _ _ (huv0 _ _ (hchC 1 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 1 _))⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT5 _, hT5 _, hT5 _⟩
      · refine natDegree_const_mul_le (huv0 _ _ hw1s hw2s) (natDegree_add_le_of ?_ ?_)
        · refine le_trans (natDegree_sumSq3_le (a := 0) (b := 5) ?_ ?_) (by omega)
          · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT6 _, hT6 _, hT6 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 0) (b := 5) ?_ ?_) (by omega)
          · exact hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT6 _
      · refine natDegree_add_le_of ?_ ?_
        · refine le_trans (natDegree_sumSq6_le (a := 0) (b := 5) ?_ ?_) (by omega)
          · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 0 _)), huv0 _ _ (hchC 1 _) (hchC 1 _),
              hadd0 _ _ (huv0 _ _ (hchC 1 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 1 _)), huv0 _ _ (hchC 2 _) (hchC 2 _)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
        · refine le_trans (natDegree_sumSq3_le (a := 0) (b := 5) ?_ ?_) (by omega)
          · exact ⟨hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 0 _)),
              hsub0 _ _ (huv0 _ _ (hchC 1 _) (hchC 2 _)) (huv0 _ _ (hchC 2 _) (hchC 1 _))⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT6 _, hT6 _, hT6 _⟩
      · refine natDegree_sumSqEdge_le (du1 := 0) (dv1 := 0) (a1 := 0) (a2 := 0) (b := 5) hw1s hw2s ?_ ?_ ?_ (by omega) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 0 _) (hchC 2 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 2 _)⟩
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 0 _) (hchC 2 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 2 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
    · refine natDegree_const_mul_le hcB ?_
      refine natDegree_add_le_of ?_ ?_
      · refine le_trans (natDegree_mul_le_of (b := 8) hs2v (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq3_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT5 _
      · refine le_trans (natDegree_mul_le_of (b := 8) (natDegree_mul_le_of hs1v hs2v) (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq3_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), hadd0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _)),
              huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
            exact ⟨hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 0) (b := 4) ?_ ?_) (by omega)
          · exact hsub0 _ _ (huv0 _ _ (hchC 0 _) (hchC 1 _)) (huv0 _ _ (hchC 1 _) (hchC 0 _))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT5 _
  · unfold evalSymH prepSymSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT11 : ∀ p : T11, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X) (cheb 5 Polynomial.X) (cheb 6 Polynomial.X)
        (cheb 7 Polynomial.X) (cheb 8 Polynomial.X) (cheb 9 Polynomial.X) (cheb 10 Polynomial.X)).natDegree ≤ 10 :=
      fun p => T11.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
        (le_trans (hch 5) (by omega)) (le_trans (hch 6) (by omega)) (le_trans (hch 7) (by omega))
        (le_trans (hch 8) (by omega)) (le_trans (hch 9) (by omega)) (le_trans (hch 10) (by omega))
    refine natDegree_add_le_of (hT11 B.h0) ?_
    refine le_trans (natDegree_evalHRestSym_le (du := 0) (dv := 0) (dc := 10)
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩ ?_) (by omega)
    intro e he; rw [List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact hT11 x.2.2

private lemma natDegree_evalSymDiff_w1 (B : SymBlockData) (t w2 : ℝ) :
    (evalSymDiff B (Polynomial.C t) Polynomial.X (Polynomial.C w2)).natDegree ≤ 4 := by
  unfold evalSymDiff
  rw [evalSymF_eq_fScaled]
  refine natDegree_sub_le_of (natDegree_add_le_of (natDegree_fScaled_w1 B.piece B.piece t w2) ?_) ?_
  · unfold evalSymSOS prepSymSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hC : ∀ a : ℝ, (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT5 : ∀ p : T5, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T5.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
    have hT6 : ∀ p : T6, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T6.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _) (hchC 5 _)
    have hs1v : (1 + Polynomial.C t).natDegree ≤ 0 := natDegree_add_le_of (by simp) (hC t)
    have hs2v : ((B.c0 : Polynomial ℝ) - (B.c1 : Polynomial ℝ) * Polynomial.X -
        (B.c1 : Polynomial ℝ) * Polynomial.C w2 - Polynomial.X * Polynomial.C w2 -
        32 * Polynomial.C t).natDegree ≤ 1 := by
      have hc0 : ((B.c0 : Polynomial ℝ)).natDegree ≤ 1 := by change (Polynomial.C (B.c0 : ℝ)).natDegree ≤ 1; simp
      have h1 : ((B.c1 : Polynomial ℝ) * Polynomial.X).natDegree ≤ 1 := natDegree_intCast_mul_le _ _ _ hX
      have h2 : ((B.c1 : Polynomial ℝ) * Polynomial.C w2).natDegree ≤ 1 := natDegree_intCast_mul_le _ _ _ (le_trans (hC w2) (by omega))
      have h3 : (Polynomial.X * Polynomial.C w2).natDegree ≤ 1 := le_trans (natDegree_mul_le_of hX (hC w2)) (by omega)
      have h4 : (32 * Polynomial.C t).natDegree ≤ 1 := natDegree_ofNat_mul_le 32 (le_trans (hC t) (by omega))
      exact natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of hc0 h1) h2) h3) h4
    have hw1s : (1 - (Polynomial.X : Polynomial ℝ) * Polynomial.X).natDegree ≤ 2 :=
      natDegree_sub_le_of (by simp) (natDegree_mul_le_of hX hX)
    have hw2s : (1 - Polynomial.C w2 * Polynomial.C w2).natDegree ≤ 0 :=
      natDegree_sub_le_of (by simp) (le_trans (natDegree_mul_le_of (hC w2) (hC w2)) (by omega))
    have hcA : (873332736 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (873332736 : ℝ)).natDegree ≤ 0; simp
    have hcB : (27291648 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (27291648 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_add_le_of ?_ ?_
    · refine natDegree_const_mul_le hcA ?_
      refine natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of ?_ ?_) ?_) ?_
      · refine natDegree_const_mul_le hs1v (natDegree_add_le_of ?_ ?_)
        · refine le_trans (natDegree_sumSq6_le (a := 2) (b := 0) ?_ ?_) (by omega)
          · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 2) (hchC 2 _)) (by omega)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq3_le (a := 2) (b := 0) ?_ ?_) (by omega)
          · refine ⟨natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega)),
              natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega))⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hw1s hw2s) (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq3_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · exact natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT6 _
      · refine natDegree_add_le_of ?_ ?_
        · refine le_trans (natDegree_sumSq6_le (a := 2) (b := 0) ?_ ?_) (by omega)
          · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 2) (hchC 2 _)) (by omega)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
        · refine le_trans (natDegree_sumSq3_le (a := 2) (b := 0) ?_ ?_) (by omega)
          · refine ⟨natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega)),
              natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega))⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _⟩
      · refine natDegree_sumSqEdge_le (du1 := 2) (dv1 := 0) (a1 := 1) (a2 := 2) (b := 0) hw1s hw2s ?_ ?_ ?_ (by omega) (by omega)
        · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)⟩
        · refine ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 0 _) (hch 2)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 2)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
    · refine natDegree_const_mul_le hcB ?_
      refine natDegree_add_le_of ?_ ?_
      · refine le_trans (natDegree_mul_le_of (b := 2) hs2v (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq3_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · exact natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT5 _
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hs1v hs2v) (natDegree_add_le_of ?_ ?_)) (by omega)
        · refine le_trans (natDegree_sumSq3_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · refine ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega),
              natDegree_add_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega)),
              le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _⟩
        · refine le_trans (natDegree_sumSq1_le (a := 1) (b := 0) ?_ ?_) (by omega)
          · exact natDegree_sub_le_of (le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega)) (le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega))
          · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact hT5 _
  · unfold evalSymH prepSymSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT11 : ∀ p : T11, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t)) (cheb 6 (Polynomial.C t))
        (cheb 7 (Polynomial.C t)) (cheb 8 (Polynomial.C t)) (cheb 9 (Polynomial.C t)) (cheb 10 (Polynomial.C t))).natDegree ≤ 0 :=
      fun p => T11.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
        (hchC 5 _) (hchC 6 _) (hchC 7 _) (hchC 8 _) (hchC 9 _) (hchC 10 _)
    refine natDegree_add_le_of (le_trans (hT11 B.h0) (by omega)) ?_
    refine le_trans (natDegree_evalHRestSym_le (du := 4) (dv := 0) (dc := 0)
      ⟨le_trans (hch 0) (by omega), le_trans (hch 1) (by omega), le_trans (hch 2) (by omega), le_trans (hch 3) (by omega), le_trans (hch 4) (by omega)⟩
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩ ?_) (by omega)
    intro e he; rw [List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact hT11 x.2.2

private def checkSymSlice (B : SymBlockData) (t : ℤ) : Bool :=
  let s := prepSymSlice B t
  ([-2, -1, 0, 1, 2] : List ℤ).all fun w1 =>
    ([-2, -1, 0, 1, 2] : List ℤ).all fun w2 =>
      if w1 ≤ w2 then
        decide (evalSymF B.piece s w1 w2 + evalSymSOS B.c0 B.c1 s w1 w2 - evalSymH s w1 w2 = 0)
      else true

private lemma checkSymSlice_spec (B : SymBlockData) (t : ℤ) (h : checkSymSlice B t = true)
    (w1 w2 : ℤ) (hw1 : w1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hw2 : w2 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
    evalSymDiff B (t : ℝ) (w1 : ℝ) (w2 : ℝ) = 0 := by
  have hall : ∀ a ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ b ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      a ≤ b → evalSymDiff B t a b = 0 := by
    intro a ha b hb hab
    unfold checkSymSlice at h
    rw [List.all_eq_true] at h
    have h1 := h a ha
    rw [List.all_eq_true] at h1
    have h2 := h1 b hb
    simp only [hab, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2
  have hw1' : w1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw1
  have hw2' : w2 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw2
  have hz : evalSymDiff B t w1 w2 = 0 := by
    by_cases hle : w1 ≤ w2
    · exact hall w1 hw1' w2 hw2' hle
    · rw [← evalSymDiff_symm]
      exact hall w2 hw2' w1 hw1' (by omega)
  have hcast := evalSymDiff_map (Int.castRingHom ℝ) B t w1 w2
  simp only [eq_intCast] at hcast
  rw [← hcast, hz, Int.cast_zero]

private lemma symBlock_fScaled_le_zero (B : SymBlockData)
    (hm5 : checkSymSlice B (-5) = true) (hm4 : checkSymSlice B (-4) = true)
    (hm3 : checkSymSlice B (-3) = true) (hm2 : checkSymSlice B (-2) = true)
    (hm1 : checkSymSlice B (-1) = true) (h0 : checkSymSlice B 0 = true)
    (hp1 : checkSymSlice B 1 = true) (hp2 : checkSymSlice B 2 = true)
    (hp3 : checkSymSlice B 3 = true) (hp4 : checkSymSlice B 4 = true)
    (hp5 : checkSymSlice B 5 = true)
    (hl1 : B.h0.a0 + B.h0.natAbsTail +
      (B.hr.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum ≤ 0)
    (t w1 w2 : ℝ) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hs2 : 0 ≤ (B.c0 : ℝ) - (B.c1 : ℝ) * w1 - (B.c1 : ℝ) * w2 - w1 * w2 - 32 * t)
    (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1) :
    fScaled B.piece B.piece t w1 w2 ≤ 0 := by
  have hvanish : ∀ t' u' v' : ℝ, evalSymDiff B t' u' v' = 0 := by
    let St : Finset ℤ := {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5}
    let S5 : Finset ℤ := {-2, -1, 0, 1, 2}
    refine vanish_3d_of_grid (fun a b c => evalSymDiff B a b c) St S5 S5 ?_ ?_ ?_ ?_
    · intro u v
      refine ⟨evalSymDiff B Polynomial.X (Polynomial.C u) (Polynomial.C v), ?_, ?_⟩
      · have hdeg := natDegree_evalSymDiff_t B u v
        have hcard : St.card = 11 := by decide
        omega
      · intro x
        have hm := evalSymDiff_map (Polynomial.evalRingHom x) B Polynomial.X (Polynomial.C u) (Polynomial.C v)
        simpa using hm
    · intro tz v
      refine ⟨evalSymDiff B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C v), ?_, ?_⟩
      · have hdeg := natDegree_evalSymDiff_w1 B (tz : ℝ) v
        have hcard : S5.card = 5 := by decide
        omega
      · intro x
        have hm := evalSymDiff_map (Polynomial.evalRingHom x) B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C v)
        simpa using hm
    · intro tz uz
      refine ⟨evalSymDiff B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C (uz : ℝ)), ?_, ?_⟩
      · have hdeg := natDegree_evalSymDiff_w1 B (tz : ℝ) (uz : ℝ)
        have hcard : S5.card = 5 := by decide
        omega
      · intro x
        have hm := evalSymDiff_map (Polynomial.evalRingHom x) B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C (uz : ℝ))
        simpa [evalSymDiff_symm] using hm
    · intro tz htz uz huz vz hvz
      simp only [St, Finset.mem_insert, Finset.mem_singleton] at htz
      rcases htz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact checkSymSlice_spec B (-5) hm5 uz vz huz hvz
      · exact checkSymSlice_spec B (-4) hm4 uz vz huz hvz
      · exact checkSymSlice_spec B (-3) hm3 uz vz huz hvz
      · exact checkSymSlice_spec B (-2) hm2 uz vz huz hvz
      · exact checkSymSlice_spec B (-1) hm1 uz vz huz hvz
      · exact checkSymSlice_spec B 0 h0 uz vz huz hvz
      · exact checkSymSlice_spec B 1 hp1 uz vz huz hvz
      · exact checkSymSlice_spec B 2 hp2 uz vz huz hvz
      · exact checkSymSlice_spec B 3 hp3 uz vz huz hvz
      · exact checkSymSlice_spec B 4 hp4 uz vz huz hvz
      · exact checkSymSlice_spec B 5 hp5 uz vz huz hvz
  have heq := hvanish t w1 w2
  unfold evalSymDiff at heq
  rw [evalSymF_eq_fScaled] at heq
  have hsos := evalSymSOS_nonneg B t w1 w2 ht1 hs2 hw1a hw1b hw2a hw2b
  have hH : evalSymH (prepSymSlice B t) w1 w2 ≤ 0 :=
    evalH_sym_le_zero B.h0 B.hr t w1 w2 ht1 ht2 hw1a hw1b hw2a hw2b hl1
  linarith

-- Non-symmetric 3D block (0, 1)
private structure NSBlockData where
  s1 : List (V9 T5)
  s2 : List (V4 T5)
  su : List (V6 T6)
  sv : List (V6 T6)
  s4 : List (V4 T6)
  s5 : List (V9 T6)
  s6 : List (V4 T5)
  h0 : T11
  hr : List (ℕ × ℕ × T11)

private structure NSSlice (R : Type*) where
  t : R
  l0 : R
  l1 : R
  l2 : R
  l3 : R
  l4 : R
  l5 : R
  l6 : R
  l7 : R
  l8 : R
  l9 : R
  l10 : R
  s1 : List (V9 R)
  s2 : List (V4 R)
  su : List (V6 R)
  sv : List (V6 R)
  s4 : List (V4 R)
  s5 : List (V9 R)
  s6 : List (V4 R)
  h0 : R
  hr : List (ℕ × ℕ × R)

private def prepNSSlice {R : Type*} [CommRing R] (B : NSBlockData) (t : R) : NSSlice R :=
  let t0 := cheb 0 t; let t1 := cheb 1 t; let t2 := cheb 2 t; let t3 := cheb 3 t
  let t4 := cheb 4 t; let t5 := cheb 5 t; let t6 := cheb 6 t; let t7 := cheb 7 t
  let t8 := cheb 8 t; let t9 := cheb 9 t; let t10 := cheb 10 t
  { t := t
    l0 := leg256 0 t, l1 := leg256 1 t, l2 := leg256 2 t, l3 := leg256 3 t
    l4 := leg256 4 t, l5 := leg256 5 t, l6 := leg256 6 t, l7 := leg256 7 t
    l8 := leg256 8 t, l9 := leg256 9 t, l10 := leg256 10 t
    s1 := B.s1.map (cV9_5 t0 t1 t2 t3 t4)
    s2 := B.s2.map (cV4_5 t0 t1 t2 t3 t4)
    su := B.su.map (cV6_6 t0 t1 t2 t3 t4 t5)
    sv := B.sv.map (cV6_6 t0 t1 t2 t3 t4 t5)
    s4 := B.s4.map (cV4_6 t0 t1 t2 t3 t4 t5)
    s5 := B.s5.map (cV9_6 t0 t1 t2 t3 t4 t5)
    s6 := B.s6.map (cV4_5 t0 t1 t2 t3 t4)
    h0 := B.h0.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
    hr := B.hr.map fun e => (e.1, e.2.1, e.2.2.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10) }

private def evalNSSOS {R : Type*} [CommRing R] (s : NSSlice R) (w1 w2 : R) : R :=
  let u0 := cheb 0 w1; let u1 := cheb 1 w1; let u2 := cheb 2 w1
  let v0 := cheb 0 w2; let v1 := cheb 1 w2; let v2 := cheb 2 w2
  let uv22 : V9 R := ⟨u0*v0, u0*v1, u0*v2, u1*v0, u1*v1, u1*v2, u2*v0, u2*v1, u2*v2⟩
  let uv11 : V4 R := ⟨u0*v0, u0*v1, u1*v0, u1*v1⟩
  let uv12 : V6 R := ⟨u0*v0, u0*v1, u0*v2, u1*v0, u1*v1, u1*v2⟩
  let uv21 : V6 R := ⟨u0*v0, u0*v1, u1*v0, u1*v1, u2*v0, u2*v1⟩
  let s1v := 1 + s.t
  let s2v := (17 : R) - 5 * w1 - 3 * w2 - w1 * w2 - 32 * s.t
  let w1s := 1 - w1 * w1
  let w2s := 1 - w2 * w2
  (873332736 : R) * (
    s1v * sumSq9 uv22 s.s1 +
    w1s * sumSq6 uv12 s.su +
    w2s * sumSq6 uv21 s.sv +
    (w1s * w2s) * sumSq4 uv11 s.s4 +
    sumSq9 uv22 s.s5) +
  (27291648 : R) * (
    s2v * sumSq4 uv11 s.s2 +
    (s1v * s2v) * sumSq4 uv11 s.s6)

private def evalNSH {R : Type*} [CommRing R] (s : NSSlice R) (w1 w2 : R) : R :=
  s.h0 + evalHRestNS (cheb 0 w1) (cheb 1 w1) (cheb 2 w1) (cheb 3 w1) (cheb 4 w1)
                     (cheb 0 w2) (cheb 1 w2) (cheb 2 w2) (cheb 3 w2) (cheb 4 w2) s.hr

private def evalNSF {R : Type*} [CommRing R] (s : NSSlice R) (w1 w2 : R) : R :=
  (65536000 : R) * (beta0.evalCheb w1 * beta1.evalCheb w2) +
  (3411456 : R) * (
    s.l0 * sumFac false true w1 w2 A_fac_0 +
    s.l1 * sumFac false true w1 w2 A_fac_1 +
    s.l2 * sumFac false true w1 w2 A_fac_2 +
    s.l3 * sumFac false true w1 w2 A_fac_3 +
    s.l4 * sumFac false true w1 w2 A_fac_4 +
    s.l5 * sumFac false true w1 w2 A_fac_5 +
    s.l6 * sumFac false true w1 w2 A_fac_6 +
    s.l7 * sumFac false true w1 w2 A_fac_7 +
    s.l8 * sumFac false true w1 w2 A_fac_8 +
    s.l9 * sumFac false true w1 w2 A_fac_9 +
    s.l10 * sumFac false true w1 w2 A_fac_10)

private def evalNSDiff {R : Type*} [CommRing R] (B : NSBlockData) (t w1 w2 : R) : R :=
  evalNSF (prepNSSlice B t) w1 w2 +
  evalNSSOS (prepNSSlice B t) w1 w2 -
  evalNSH (prepNSSlice B t) w1 w2

private lemma evalNSF_eq_fScaled {R : Type*} [CommRing R] (B : NSBlockData) (t w1 w2 : R) :
    evalNSF (prepNSSlice B t) w1 w2 = fScaled false true t w1 w2 := rfl

private lemma evalNSDiff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (B : NSBlockData) (t w1 w2 : R) :
    φ (evalNSDiff B t w1 w2) = evalNSDiff B (φ t) (φ w1) (φ w2) := by
  unfold evalNSDiff evalNSF evalNSSOS evalNSH prepNSSlice
  have h1 : ∀ (l : List (V9 T5)) (a b c d e : R),
      (l.map (cV9_5 a b c d e)).map (V9.map φ) = l.map (cV9_5 (φ a) (φ b) (φ c) (φ d) (φ e)) := by
    intro l a b c d e; induction l with | nil => rfl | cons x xs ih => simp [cV9_5, V9.map, T5.eval_map, ih]
  have h2 : ∀ (l : List (V4 T5)) (a b c d e : R),
      (l.map (cV4_5 a b c d e)).map (V4.map φ) = l.map (cV4_5 (φ a) (φ b) (φ c) (φ d) (φ e)) := by
    intro l a b c d e; induction l with | nil => rfl | cons x xs ih => simp [cV4_5, V4.map, T5.eval_map, ih]
  have h3 : ∀ (l : List (V6 T6)) (a b c d e f : R),
      (l.map (cV6_6 a b c d e f)).map (V6.map φ) = l.map (cV6_6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [cV6_6, V6.map, T6.eval_map, ih]
  have h4 : ∀ (l : List (V4 T6)) (a b c d e f : R),
      (l.map (cV4_6 a b c d e f)).map (V4.map φ) = l.map (cV4_6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [cV4_6, V4.map, T6.eval_map, ih]
  have h5 : ∀ (l : List (V9 T6)) (a b c d e f : R),
      (l.map (cV9_6 a b c d e f)).map (V9.map φ) = l.map (cV9_6 (φ a) (φ b) (φ c) (φ d) (φ e) (φ f)) := by
    intro l a b c d e f; induction l with | nil => rfl | cons x xs ih => simp [cV9_6, V9.map, T6.eval_map, ih]
  have h6 : ∀ (l : List (ℕ × ℕ × T11)) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : R),
      (l.map fun e => (e.1, e.2.1, e.2.2.eval t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10)).map (fun e => (e.1, e.2.1, φ e.2.2)) =
      l.map fun e => (e.1, e.2.1, e.2.2.eval (φ t0) (φ t1) (φ t2) (φ t3) (φ t4) (φ t5) (φ t6) (φ t7) (φ t8) (φ t9) (φ t10)) := by
    intro l t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
    induction l with | nil => rfl | cons x xs ih => simp [T11.eval_map, ih]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one,
             V5.evalCheb_map, leg256_map, sumFac_map, cheb_map,
             sumSq9_map, sumSq6_map, sumSq4_map, V9.map, V6.map, V4.map,
             T11.eval_map, evalHRestNS_map, h1, h2, h3, h4, h5, h6]

private lemma evalNSSOS_nonneg (B : NSBlockData) (t w1 w2 : ℝ)
    (ht : -1 ≤ t) (hs2 : 0 ≤ (17 : ℝ) - 5 * w1 - 3 * w2 - w1 * w2 - 32 * t)
    (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1) :
    0 ≤ evalNSSOS (prepNSSlice B t) w1 w2 := by
  unfold evalNSSOS
  dsimp only
  have hs1 : 0 ≤ 1 + (prepNSSlice B t).t := by simp only [prepNSSlice]; linarith
  have hs2' : 0 ≤ (17 : ℝ) - 5 * w1 - 3 * w2 - w1 * w2 - 32 * (prepNSSlice B t).t := by
    simp only [prepNSSlice]; exact hs2
  have hw1 : 0 ≤ 1 - w1 * w1 := by nlinarith
  have hw2 : 0 ≤ 1 - w2 * w2 := by nlinarith
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
  · refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) (sumSq9_nonneg _ _)
    · exact mul_nonneg hs1 (sumSq9_nonneg _ _)
    · exact mul_nonneg hw1 (sumSq6_nonneg _ _)
    · exact mul_nonneg hw2 (sumSq6_nonneg _ _)
    · exact mul_nonneg (mul_nonneg hw1 hw2) (sumSq4_nonneg _ _)
  · exact add_nonneg
      (mul_nonneg hs2' (sumSq4_nonneg _ _))
      (mul_nonneg (mul_nonneg hs1 hs2') (sumSq4_nonneg _ _))

private lemma natDegree_evalNSDiff_t (B : NSBlockData) (w1 w2 : ℝ) :
    (evalNSDiff B Polynomial.X (Polynomial.C w1) (Polynomial.C w2)).natDegree ≤ 10 := by
  unfold evalNSDiff
  rw [evalNSF_eq_fScaled]
  refine natDegree_sub_le_of (natDegree_add_le_of (natDegree_fScaled_t false true w1 w2) ?_) ?_
  · unfold evalNSSOS prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hC : ∀ a : ℝ, (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT5 : ∀ p : T5, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X)).natDegree ≤ 4 := fun p =>
      T5.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
    have hT6 : ∀ p : T6, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X) (cheb 5 Polynomial.X)).natDegree ≤ 5 := fun p =>
      T6.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
        (le_trans (hch 5) (by omega))
    have huv0 : ∀ (p q : Polynomial ℝ), p.natDegree ≤ 0 → q.natDegree ≤ 0 → (p * q).natDegree ≤ 0 :=
      fun p q hp hq => le_trans (natDegree_mul_le_of hp hq) (by omega)
    have hs1v : (1 + (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := natDegree_add_le_of (by simp) hX
    have hs2v : ((17 : Polynomial ℝ) - 5 * Polynomial.C w1 - 3 * Polynomial.C w2 -
        Polynomial.C w1 * Polynomial.C w2 - 32 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := by
      have h17 : (17 : Polynomial ℝ).natDegree ≤ 1 := by change (Polynomial.C (17 : ℝ)).natDegree ≤ 1; simp
      have h1 : (5 * Polynomial.C w1).natDegree ≤ 1 := natDegree_ofNat_mul_le 5 (le_trans (hC w1) (by omega))
      have h2 : (3 * Polynomial.C w2).natDegree ≤ 1 := natDegree_ofNat_mul_le 3 (le_trans (hC w2) (by omega))
      have h3 : (Polynomial.C w1 * Polynomial.C w2).natDegree ≤ 1 := le_trans (huv0 _ _ (hC w1) (hC w2)) (by omega)
      have h4 : (32 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := natDegree_ofNat_mul_le 32 hX
      exact natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of h17 h1) h2) h3) h4
    have hw1s : (1 - Polynomial.C w1 * Polynomial.C w1).natDegree ≤ 0 :=
      natDegree_sub_le_of (by simp) (huv0 _ _ (hC w1) (hC w1))
    have hw2s : (1 - Polynomial.C w2 * Polynomial.C w2).natDegree ≤ 0 :=
      natDegree_sub_le_of (by simp) (huv0 _ _ (hC w2) (hC w2))
    have hcA : (873332736 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (873332736 : ℝ)).natDegree ≤ 0; simp
    have hcB : (27291648 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (27291648 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_add_le_of ?_ ?_
    · refine natDegree_const_mul_le hcA ?_
      refine natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of ?_ ?_) ?_) ?_) ?_
      · refine le_trans (natDegree_mul_le_of (b := 8) hs1v ?_) (by omega)
        refine le_trans (natDegree_sumSq9_le (a := 0) (b := 4) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 0 _) (hchC 2 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 2 _),
            huv0 _ _ (hchC 2 _) (hchC 0 _), huv0 _ _ (hchC 2 _) (hchC 1 _), huv0 _ _ (hchC 2 _) (hchC 2 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine natDegree_const_mul_le hw1s ?_
        refine le_trans (natDegree_sumSq6_le (a := 0) (b := 5) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 0 _) (hchC 2 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 2 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine natDegree_const_mul_le hw2s ?_
        refine le_trans (natDegree_sumSq6_le (a := 0) (b := 5) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 0 _),
            huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 2 _) (hchC 0 _), huv0 _ _ (hchC 2 _) (hchC 1 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine natDegree_const_mul_le (huv0 _ _ hw1s hw2s) ?_
        refine le_trans (natDegree_sumSq4_le (a := 0) (b := 5) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_sumSq9_le (a := 0) (b := 5) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _), huv0 _ _ (hchC 0 _) (hchC 2 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _), huv0 _ _ (hchC 1 _) (hchC 2 _),
            huv0 _ _ (hchC 2 _) (hchC 0 _), huv0 _ _ (hchC 2 _) (hchC 1 _), huv0 _ _ (hchC 2 _) (hchC 2 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
    · refine natDegree_const_mul_le hcB ?_
      refine natDegree_add_le_of ?_ ?_
      · refine le_trans (natDegree_mul_le_of (b := 8) hs2v ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 0) (b := 4) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 8) (natDegree_mul_le_of hs1v hs2v) ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 0) (b := 4) ?_ ?_) (by omega)
        · exact ⟨huv0 _ _ (hchC 0 _) (hchC 0 _), huv0 _ _ (hchC 0 _) (hchC 1 _),
            huv0 _ _ (hchC 1 _) (hchC 0 _), huv0 _ _ (hchC 1 _) (hchC 1 _)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
  · unfold evalNSH prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT11 : ∀ p : T11, (p.eval (cheb 0 Polynomial.X) (cheb 1 Polynomial.X) (cheb 2 Polynomial.X)
        (cheb 3 Polynomial.X) (cheb 4 Polynomial.X) (cheb 5 Polynomial.X) (cheb 6 Polynomial.X)
        (cheb 7 Polynomial.X) (cheb 8 Polynomial.X) (cheb 9 Polynomial.X) (cheb 10 Polynomial.X)).natDegree ≤ 10 :=
      fun p => T11.natDegree_eval_le p (le_trans (hch 0) (by omega)) (le_trans (hch 1) (by omega))
        (le_trans (hch 2) (by omega)) (le_trans (hch 3) (by omega)) (le_trans (hch 4) (by omega))
        (le_trans (hch 5) (by omega)) (le_trans (hch 6) (by omega)) (le_trans (hch 7) (by omega))
        (le_trans (hch 8) (by omega)) (le_trans (hch 9) (by omega)) (le_trans (hch 10) (by omega))
    refine natDegree_add_le_of (hT11 B.h0) ?_
    refine le_trans (natDegree_evalHRestNS_le (du := 0) (dv := 0) (dc := 10)
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩ ?_) (by omega)
    intro e he; rw [List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact hT11 x.2.2

private lemma natDegree_evalNSDiff_w1 (B : NSBlockData) (t w2 : ℝ) :
    (evalNSDiff B (Polynomial.C t) Polynomial.X (Polynomial.C w2)).natDegree ≤ 4 := by
  unfold evalNSDiff
  rw [evalNSF_eq_fScaled]
  refine natDegree_sub_le_of (natDegree_add_le_of (natDegree_fScaled_w1 false true t w2) ?_) ?_
  · unfold evalNSSOS prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hC : ∀ a : ℝ, (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT5 : ∀ p : T5, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T5.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
    have hT6 : ∀ p : T6, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T6.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _) (hchC 5 _)
    have hs1v : (1 + Polynomial.C t).natDegree ≤ 0 := natDegree_add_le_of (by simp) (hC t)
    have hs2v : ((17 : Polynomial ℝ) - 5 * Polynomial.X - 3 * Polynomial.C w2 -
        Polynomial.X * Polynomial.C w2 - 32 * Polynomial.C t).natDegree ≤ 1 := by
      have h17 : (17 : Polynomial ℝ).natDegree ≤ 1 := by change (Polynomial.C (17 : ℝ)).natDegree ≤ 1; simp
      have h1 : (5 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := natDegree_ofNat_mul_le 5 hX
      have h2 : (3 * Polynomial.C w2).natDegree ≤ 1 := natDegree_ofNat_mul_le 3 (le_trans (hC w2) (by omega))
      have h3 : (Polynomial.X * Polynomial.C w2).natDegree ≤ 1 := le_trans (natDegree_mul_le_of hX (hC w2)) (by omega)
      have h4 : (32 * Polynomial.C t).natDegree ≤ 1 := natDegree_ofNat_mul_le 32 (le_trans (hC t) (by omega))
      exact natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of h17 h1) h2) h3) h4
    have hw1s : (1 - (Polynomial.X : Polynomial ℝ) * Polynomial.X).natDegree ≤ 2 :=
      natDegree_sub_le_of (by simp) (natDegree_mul_le_of hX hX)
    have hw2s : (1 - Polynomial.C w2 * Polynomial.C w2).natDegree ≤ 0 :=
      natDegree_sub_le_of (by simp) (le_trans (natDegree_mul_le_of (hC w2) (hC w2)) (by omega))
    have hcA : (873332736 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (873332736 : ℝ)).natDegree ≤ 0; simp
    have hcB : (27291648 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (27291648 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_add_le_of ?_ ?_
    · refine natDegree_const_mul_le hcA ?_
      refine natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of ?_ ?_) ?_) ?_) ?_
      · refine natDegree_const_mul_le hs1v ?_
        refine le_trans (natDegree_sumSq9_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 2) (hchC 2 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) hw1s ?_) (by omega)
        refine le_trans (natDegree_sumSq6_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine natDegree_const_mul_le hw2s ?_
        refine le_trans (natDegree_sumSq6_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hw1s hw2s) ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_sumSq9_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 0) (hchC 2 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 2 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 2) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 2) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 2) (hchC 2 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
    · refine natDegree_const_mul_le hcB ?_
      refine natDegree_add_le_of ?_ ?_
      · refine le_trans (natDegree_mul_le_of (b := 2) hs2v ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hs1v hs2v) ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hch 0) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 0) (hchC 1 _)) (by omega),
            le_trans (natDegree_mul_le_of (hch 1) (hchC 0 _)) (by omega), le_trans (natDegree_mul_le_of (hch 1) (hchC 1 _)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
  · unfold evalNSH prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT11 : ∀ p : T11, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t)) (cheb 6 (Polynomial.C t))
        (cheb 7 (Polynomial.C t)) (cheb 8 (Polynomial.C t)) (cheb 9 (Polynomial.C t)) (cheb 10 (Polynomial.C t))).natDegree ≤ 0 :=
      fun p => T11.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
        (hchC 5 _) (hchC 6 _) (hchC 7 _) (hchC 8 _) (hchC 9 _) (hchC 10 _)
    refine natDegree_add_le_of (le_trans (hT11 B.h0) (by omega)) ?_
    refine le_trans (natDegree_evalHRestNS_le (du := 4) (dv := 0) (dc := 0)
      ⟨le_trans (hch 0) (by omega), le_trans (hch 1) (by omega), le_trans (hch 2) (by omega), le_trans (hch 3) (by omega), le_trans (hch 4) (by omega)⟩
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩ ?_) (by omega)
    intro e he; rw [List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact hT11 x.2.2

private lemma natDegree_evalNSDiff_w2 (B : NSBlockData) (t w1 : ℝ) :
    (evalNSDiff B (Polynomial.C t) (Polynomial.C w1) Polynomial.X).natDegree ≤ 4 := by
  unfold evalNSDiff
  rw [evalNSF_eq_fScaled]
  refine natDegree_sub_le_of (natDegree_add_le_of (natDegree_fScaled_w2 false true t w1) ?_) ?_
  · unfold evalNSSOS prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hC : ∀ a : ℝ, (Polynomial.C a).natDegree ≤ 0 := fun _ => by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT5 : ∀ p : T5, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T5.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
    have hT6 : ∀ p : T6, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t))).natDegree ≤ 0 := fun p =>
      T6.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _) (hchC 5 _)
    have hs1v : (1 + Polynomial.C t).natDegree ≤ 0 := natDegree_add_le_of (by simp) (hC t)
    have hs2v : ((17 : Polynomial ℝ) - 5 * Polynomial.C w1 - 3 * Polynomial.X -
        Polynomial.C w1 * Polynomial.X - 32 * Polynomial.C t).natDegree ≤ 1 := by
      have h17 : (17 : Polynomial ℝ).natDegree ≤ 1 := by change (Polynomial.C (17 : ℝ)).natDegree ≤ 1; simp
      have h1 : (5 * Polynomial.C w1).natDegree ≤ 1 := natDegree_ofNat_mul_le 5 (le_trans (hC w1) (by omega))
      have h2 : (3 * (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := natDegree_ofNat_mul_le 3 hX
      have h3 : (Polynomial.C w1 * Polynomial.X).natDegree ≤ 1 := le_trans (natDegree_mul_le_of (hC w1) hX) (by omega)
      have h4 : (32 * Polynomial.C t).natDegree ≤ 1 := natDegree_ofNat_mul_le 32 (le_trans (hC t) (by omega))
      exact natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of (natDegree_sub_le_of h17 h1) h2) h3) h4
    have hw1s : (1 - Polynomial.C w1 * Polynomial.C w1).natDegree ≤ 0 :=
      natDegree_sub_le_of (by simp) (le_trans (natDegree_mul_le_of (hC w1) (hC w1)) (by omega))
    have hw2s : (1 - (Polynomial.X : Polynomial ℝ) * Polynomial.X).natDegree ≤ 2 :=
      natDegree_sub_le_of (by simp) (natDegree_mul_le_of hX hX)
    have hcA : (873332736 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (873332736 : ℝ)).natDegree ≤ 0; simp
    have hcB : (27291648 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (27291648 : ℝ)).natDegree ≤ 0; simp
    refine natDegree_add_le_of ?_ ?_
    · refine natDegree_const_mul_le hcA ?_
      refine natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of ?_ ?_) ?_) ?_) ?_
      · refine natDegree_const_mul_le hs1v ?_
        refine le_trans (natDegree_sumSq9_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 0 _) (hch 2)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 2)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 2 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 2 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 2 _) (hch 2)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine natDegree_const_mul_le hw1s ?_
        refine le_trans (natDegree_sumSq6_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 0 _) (hch 2)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 2)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) hw2s ?_) (by omega)
        refine le_trans (natDegree_sumSq6_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 2 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 2 _) (hch 1)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hw1s hw2s) ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT6 _, hT6 _, hT6 _, hT6 _⟩
      · refine le_trans (natDegree_sumSq9_le (a := 2) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 0 _) (hch 2)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 2)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 2 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 2 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 2 _) (hch 2)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs
          exact ⟨hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _, hT6 _⟩
    · refine natDegree_const_mul_le hcB ?_
      refine natDegree_add_le_of ?_ ?_
      · refine le_trans (natDegree_mul_le_of (b := 2) hs2v ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
      · refine le_trans (natDegree_mul_le_of (b := 2) (natDegree_mul_le_of hs1v hs2v) ?_) (by omega)
        refine le_trans (natDegree_sumSq4_le (a := 1) (b := 0) ?_ ?_) (by omega)
        · exact ⟨le_trans (natDegree_mul_le_of (hchC 0 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 0 _) (hch 1)) (by omega),
            le_trans (natDegree_mul_le_of (hchC 1 _) (hch 0)) (by omega), le_trans (natDegree_mul_le_of (hchC 1 _) (hch 1)) (by omega)⟩
        · intro s hs; rw [List.mem_map] at hs; obtain ⟨m, _, rfl⟩ := hs; exact ⟨hT5 _, hT5 _, hT5 _, hT5 _⟩
  · unfold evalNSH prepNSSlice
    dsimp only
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have hch : ∀ n, (cheb n (Polynomial.X : Polynomial ℝ)).natDegree ≤ n := fun n => by
      simpa using natDegree_cheb_le n Polynomial.X 1 hX
    have hchC : ∀ n (a : ℝ), (cheb n (Polynomial.C a)).natDegree ≤ 0 := fun n a => by
      rw [← cheb_map (Polynomial.C : ℝ →+* Polynomial ℝ)]; simp
    have hT11 : ∀ p : T11, (p.eval (cheb 0 (Polynomial.C t)) (cheb 1 (Polynomial.C t)) (cheb 2 (Polynomial.C t))
        (cheb 3 (Polynomial.C t)) (cheb 4 (Polynomial.C t)) (cheb 5 (Polynomial.C t)) (cheb 6 (Polynomial.C t))
        (cheb 7 (Polynomial.C t)) (cheb 8 (Polynomial.C t)) (cheb 9 (Polynomial.C t)) (cheb 10 (Polynomial.C t))).natDegree ≤ 0 :=
      fun p => T11.natDegree_eval_le p (hchC 0 _) (hchC 1 _) (hchC 2 _) (hchC 3 _) (hchC 4 _)
        (hchC 5 _) (hchC 6 _) (hchC 7 _) (hchC 8 _) (hchC 9 _) (hchC 10 _)
    refine natDegree_add_le_of (le_trans (hT11 B.h0) (by omega)) ?_
    refine le_trans (natDegree_evalHRestNS_le (du := 0) (dv := 4) (dc := 0)
      ⟨hchC 0 _, hchC 1 _, hchC 2 _, hchC 3 _, hchC 4 _⟩
      ⟨le_trans (hch 0) (by omega), le_trans (hch 1) (by omega), le_trans (hch 2) (by omega), le_trans (hch 3) (by omega), le_trans (hch 4) (by omega)⟩ ?_) (by omega)
    intro e he; rw [List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact hT11 x.2.2

private def checkNSSlice (B : NSBlockData) (t : ℤ) : Bool :=
  let s := prepNSSlice B t
  ([-2, -1, 0, 1, 2] : List ℤ).all fun w1 =>
    ([-2, -1, 0, 1, 2] : List ℤ).all fun w2 =>
      decide (evalNSF s w1 w2 + evalNSSOS s w1 w2 - evalNSH s w1 w2 = 0)

private lemma checkNSSlice_spec (B : NSBlockData) (t : ℤ) (h : checkNSSlice B t = true)
    (w1 w2 : ℤ) (hw1 : w1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hw2 : w2 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
    evalNSDiff B (t : ℝ) (w1 : ℝ) (w2 : ℝ) = 0 := by
  have hw1' : w1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw1
  have hw2' : w2 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hw2
  unfold checkNSSlice at h
  rw [List.all_eq_true] at h
  have h1 := h w1 hw1'
  rw [List.all_eq_true] at h1
  have hz : evalNSDiff B t w1 w2 = 0 := of_decide_eq_true (h1 w2 hw2')
  have hcast := evalNSDiff_map (Int.castRingHom ℝ) B t w1 w2
  simp only [eq_intCast] at hcast
  rw [← hcast, hz, Int.cast_zero]

private lemma nsBlock_fScaled_le_zero (B : NSBlockData)
    (hm5 : checkNSSlice B (-5) = true) (hm4 : checkNSSlice B (-4) = true)
    (hm3 : checkNSSlice B (-3) = true) (hm2 : checkNSSlice B (-2) = true)
    (hm1 : checkNSSlice B (-1) = true) (h0 : checkNSSlice B 0 = true)
    (hp1 : checkNSSlice B 1 = true) (hp2 : checkNSSlice B 2 = true)
    (hp3 : checkNSSlice B 3 = true) (hp4 : checkNSSlice B 4 = true)
    (hp5 : checkNSSlice B 5 = true)
    (hl1 : B.h0.a0 + B.h0.natAbsTail + (B.hr.map fun e => e.2.2.natAbsSum).sum ≤ 0)
    (t w1 w2 : ℝ) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hs2 : 0 ≤ (17 : ℝ) - 5 * w1 - 3 * w2 - w1 * w2 - 32 * t)
    (hw1a : -1 ≤ w1) (hw1b : w1 ≤ 1) (hw2a : -1 ≤ w2) (hw2b : w2 ≤ 1) :
    fScaled false true t w1 w2 ≤ 0 := by
  have hvanish : ∀ t' u' v' : ℝ, evalNSDiff B t' u' v' = 0 := by
    let St : Finset ℤ := {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5}
    let S5 : Finset ℤ := {-2, -1, 0, 1, 2}
    refine vanish_3d_of_grid (fun a b c => evalNSDiff B a b c) St S5 S5 ?_ ?_ ?_ ?_
    · intro u v
      refine ⟨evalNSDiff B Polynomial.X (Polynomial.C u) (Polynomial.C v), ?_, ?_⟩
      · have hdeg := natDegree_evalNSDiff_t B u v
        have hcard : St.card = 11 := by decide
        omega
      · intro x
        have hm := evalNSDiff_map (Polynomial.evalRingHom x) B Polynomial.X (Polynomial.C u) (Polynomial.C v)
        simpa using hm
    · intro tz v
      refine ⟨evalNSDiff B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C v), ?_, ?_⟩
      · have hdeg := natDegree_evalNSDiff_w1 B (tz : ℝ) v
        have hcard : S5.card = 5 := by decide
        omega
      · intro x
        have hm := evalNSDiff_map (Polynomial.evalRingHom x) B (Polynomial.C (tz : ℝ)) Polynomial.X (Polynomial.C v)
        simpa using hm
    · intro tz uz
      refine ⟨evalNSDiff B (Polynomial.C (tz : ℝ)) (Polynomial.C (uz : ℝ)) Polynomial.X, ?_, ?_⟩
      · have hdeg := natDegree_evalNSDiff_w2 B (tz : ℝ) (uz : ℝ)
        have hcard : S5.card = 5 := by decide
        omega
      · intro x
        have hm := evalNSDiff_map (Polynomial.evalRingHom x) B (Polynomial.C (tz : ℝ)) (Polynomial.C (uz : ℝ)) Polynomial.X
        simpa using hm
    · intro tz htz uz huz vz hvz
      simp only [St, Finset.mem_insert, Finset.mem_singleton] at htz
      rcases htz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact checkNSSlice_spec B (-5) hm5 uz vz huz hvz
      · exact checkNSSlice_spec B (-4) hm4 uz vz huz hvz
      · exact checkNSSlice_spec B (-3) hm3 uz vz huz hvz
      · exact checkNSSlice_spec B (-2) hm2 uz vz huz hvz
      · exact checkNSSlice_spec B (-1) hm1 uz vz huz hvz
      · exact checkNSSlice_spec B 0 h0 uz vz huz hvz
      · exact checkNSSlice_spec B 1 hp1 uz vz huz hvz
      · exact checkNSSlice_spec B 2 hp2 uz vz huz hvz
      · exact checkNSSlice_spec B 3 hp3 uz vz huz hvz
      · exact checkNSSlice_spec B 4 hp4 uz vz huz hvz
      · exact checkNSSlice_spec B 5 hp5 uz vz huz hvz
  have heq := hvanish t w1 w2
  unfold evalNSDiff at heq
  rw [evalNSF_eq_fScaled] at heq
  have hsos := evalNSSOS_nonneg B t w1 w2 ht1 hs2 hw1a hw1b hw2a hw2b
  have hH : evalNSH (prepNSSlice B t) w1 w2 ≤ 0 :=
    evalH_ns_le_zero B.h0 B.hr t w1 w2 ht1 ht2 hw1a hw1b hw2a hw2b hl1
  linarith

-- Bundle the three concrete 3D blocks
private def blk00 : SymBlockData :=
  { piece := false, c0 := 23, c1 := 3
    s1p := b00_s1p, s1m := b00_s1m, s2p := b00_s2p, s2m := b00_s2m
    s4p := b00_s4p, s4m := b00_s4m, s5p := b00_s5p, s5m := b00_s5m
    s6p := b00_s6p, s6m := b00_s6m, edge := b00_edge, h0 := h00_0, hr := h00_r }

private def blk11 : SymBlockData :=
  { piece := true, c0 := 7, c1 := 5
    s1p := b11_s1p, s1m := b11_s1m, s2p := b11_s2p, s2m := b11_s2m
    s4p := b11_s4p, s4m := b11_s4m, s5p := b11_s5p, s5m := b11_s5m
    s6p := b11_s6p, s6m := b11_s6m, edge := b11_edge, h0 := h11_0, hr := h11_r }

private def blk01 : NSBlockData :=
  { s1 := b01_s1, s2 := b01_s2, su := b01_su, sv := b01_sv
    s4 := b01_s4, s5 := b01_s5, s6 := b01_s6, h0 := h01_0, hr := h01_r }

-- ============================================================================
-- Section 8: Kernel-checked certificate verifications (by decide)
-- ============================================================================

-- 1D pairwise symmetry: G0(w) + G1(-w) >= 2
private def diffPair {R : Type*} [CommRing R] (w : R) : R :=
  (80000000 : R) * (beta0.evalCheb w + beta1.evalCheb (-w)) - 1600000000000000 -
  ((8 : R) * (sumSq1D w b1_vecs + (1 - w * w) * sumSq1D w b2_vecs) +
   ((rem_b_c0 : R) + evalChebList w rem_b_rest))

private lemma diffPair_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    φ (diffPair w) = diffPair (φ w) := by
  unfold diffPair
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, map_one, map_intCast,
             V5.evalCheb_map, sumSq1D_map, evalChebList_map]

private lemma chk_pair_grid :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List ℤ).all (fun w => decide (diffPair w = 0)) = true := by decide

private lemma chk_pair_l1 : (rem_b_rest.map fun p => (Int.natAbs p.2 : ℤ)).sum ≤ rem_b_c0 := by decide

private lemma pair_ineq_real (w : ℝ) (hlo : -1 ≤ w) (hhi : w ≤ 1) :
    2 ≤ beta0.evalCheb w / 10000000 + beta1.evalCheb (-w) / 10000000 := by
  have hvan : diffPair w = 0 := by
    let S : Finset ℤ := {-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6}
    have hdeg : (diffPair (Polynomial.X : Polynomial ℝ)).natDegree < S.card := by
      have hcard : S.card = 11 := by decide
      have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
      have hnX : (-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
      have h1 : (beta0.evalCheb (Polynomial.X : Polynomial ℝ)).natDegree ≤ 4 :=
        le_trans (V5.natDegree_evalCheb_le _ hX) (by omega)
      have h2 : (beta1.evalCheb (-Polynomial.X : Polynomial ℝ)).natDegree ≤ 4 :=
        le_trans (V5.natDegree_evalCheb_le _ hnX) (by omega)
      have h3 : (sumSq1D (Polynomial.X : Polynomial ℝ) b1_vecs).natDegree ≤ 8 :=
        le_trans (natDegree_sumSq1D_le hX) (by omega)
      have h4 : (sumSq1D (Polynomial.X : Polynomial ℝ) b2_vecs).natDegree ≤ 8 :=
        le_trans (natDegree_sumSq1D_le hX) (by omega)
      have h5 : (1 - (Polynomial.X : Polynomial ℝ) * Polynomial.X).natDegree ≤ 2 :=
        natDegree_sub_le_of (by simp) (natDegree_mul_le_of hX hX)
      have h6 : (evalChebList (Polynomial.X : Polynomial ℝ) rem_b_rest).natDegree ≤ 4 := by
        refine le_trans (natDegree_evalChebList_le (dx := 1) (maxn := 4) hX ?_) (by omega)
        intro p hp; simp [rem_b_rest] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega
      have h80 : (80000000 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (80000000 : ℝ)).natDegree ≤ 0; simp
      have h16 : (1600000000000000 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (1600000000000000 : ℝ)).natDegree ≤ 0; simp
      have h8 : (8 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (8 : ℝ)).natDegree ≤ 0; simp
      have hc0 : (rem_b_c0 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (rem_b_c0 : ℝ)).natDegree ≤ 0; simp
      have hd : (diffPair (Polynomial.X : Polynomial ℝ)).natDegree ≤ 10 := by
        unfold diffPair
        refine natDegree_sub_le_of (natDegree_sub_le_of ?_ (le_trans h16 (by omega))) (natDegree_add_le_of ?_ (natDegree_add_le_of (le_trans hc0 (by omega)) (le_trans h6 (by omega))))
        · exact le_trans (natDegree_mul_le_of h80 (natDegree_add_le_of h1 h2)) (by omega)
        · exact natDegree_const_mul_le h8 (natDegree_add_le_of (le_trans h3 (by omega)) (le_trans (natDegree_mul_le_of h5 h4) (by omega)))
      omega
    have hzero : ∀ z ∈ S, (diffPair (Polynomial.X : Polynomial ℝ)).eval (z : ℝ) = 0 := by
      intro z hz
      have hz' : z ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List ℤ) := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hz
      have hchk := chk_pair_grid
      rw [List.all_eq_true] at hchk
      have hdz : diffPair z = 0 := of_decide_eq_true (hchk z hz')
      have hev := diffPair_map (Polynomial.evalRingHom (z : ℝ)) Polynomial.X
      have hci := diffPair_map (Int.castRingHom ℝ) z
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, eq_intCast] at hev hci
      rw [hev, ← hci, hdz, Int.cast_zero]
    have hall := poly_eq_zero_of_eval_zero_on_finset (diffPair Polynomial.X) S hdeg hzero w
    have hev := diffPair_map (Polynomial.evalRingHom w) Polynomial.X
    simpa using hev.symm.trans hall
  unfold diffPair at hvan
  have hs1 := sumSq1D_nonneg w b1_vecs
  have hs2 := sumSq1D_nonneg w b2_vecs
  have h1w : 0 ≤ 1 - w * w := by nlinarith
  have hrem := evalChebList_ge_zero rem_b_c0 rem_b_rest w hlo hhi chk_pair_l1
  have hmul : 0 ≤ (8 : ℝ) * (sumSq1D w b1_vecs + (1 - w * w) * sumSq1D w b2_vecs) +
      ((rem_b_c0 : ℝ) + evalChebList w rem_b_rest) := by nlinarith [mul_nonneg h1w hs2]
  linarith

-- 1D diagonal bounds: G_p(w) - f(1, (p, w), (p, w)) >= 0
private def diffDiag {R : Type*} [CommRing R] (p : Bool) (l1 l2 : List (V5 ℤ)) (c0 : ℤ) (rest : List (ℕ × ℤ)) (w : R) : R :=
  let gp := if p then beta1.evalCheb w else beta0.evalCheb w
  let sfac :=
    sumFac p p w w A_fac_0 + sumFac p p w w A_fac_1 + sumFac p p w w A_fac_2 +
    sumFac p p w w A_fac_3 + sumFac p p w w A_fac_4 + sumFac p p w w A_fac_5 +
    sumFac p p w w A_fac_6 + sumFac p p w w A_fac_7 + sumFac p p w w A_fac_8 +
    sumFac p p w w A_fac_9 + sumFac p p w w A_fac_10
  (533040000000 : R) * gp - ((4000 : R) * (gp * gp) + (53304 : R) * sfac) -
  ((53304 : R) * (sumSq1D w l1 + (1 - w * w) * sumSq1D w l2) + ((c0 : R) + evalChebList w rest))

private lemma diffDiag_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Bool) (l1 l2 : List (V5 ℤ)) (c0 : ℤ) (rest : List (ℕ × ℤ)) (w : R) :
    φ (diffDiag p l1 l2 c0 rest w) = diffDiag p l1 l2 c0 rest (φ w) := by
  unfold diffDiag
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_add, map_mul, map_ofNat,
    map_one, map_intCast, V5.evalCheb_map, sumFac_map, sumSq1D_map, evalChebList_map]

private lemma chk_diag0_grid :
    ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List ℤ).all
      (fun w => decide (diffDiag false l1_0_vecs l2_0_vecs rem_l0_c0 rem_l0_rest w = 0)) = true := by decide

private lemma chk_diag0_l1 : (rem_l0_rest.map fun p => (Int.natAbs p.2 : ℤ)).sum ≤ rem_l0_c0 := by decide

private lemma chk_diag1_grid :
    ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List ℤ).all
      (fun w => decide (diffDiag true l1_1_vecs l2_1_vecs rem_l1_c0 rem_l1_rest w = 0)) = true := by decide

private lemma chk_diag1_l1 : (rem_l1_rest.map fun p => (Int.natAbs p.2 : ℤ)).sum ≤ rem_l1_c0 := by decide

private lemma diag_ineq_real (p : Bool) (l1 l2 : List (V5 ℤ)) (c0 : ℤ) (rest : List (ℕ × ℤ))
    (hgrid : ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List ℤ).all
      (fun w => decide (diffDiag p l1 l2 c0 rest w = 0)) = true)
    (hl1 : (rest.map fun q => (Int.natAbs q.2 : ℤ)).sum ≤ c0)
    (hrest_deg : ∀ q ∈ rest, q.1 ≤ 8)
    (w : ℝ) (hlo : -1 ≤ w) (hhi : w ≤ 1) :
    let gp := if p then beta1.evalCheb w else beta0.evalCheb w
    (4000 : ℝ) * (gp * gp) + (53304 : ℝ) * (
      sumFac p p w w A_fac_0 + sumFac p p w w A_fac_1 + sumFac p p w w A_fac_2 +
      sumFac p p w w A_fac_3 + sumFac p p w w A_fac_4 + sumFac p p w w A_fac_5 +
      sumFac p p w w A_fac_6 + sumFac p p w w A_fac_7 + sumFac p p w w A_fac_8 +
      sumFac p p w w A_fac_9 + sumFac p p w w A_fac_10) ≤ (533040000000 : ℝ) * gp := by
  have hvan : diffDiag p l1 l2 c0 rest w = 0 := by
    let S : Finset ℤ := {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5}
    have hdeg : (diffDiag p l1 l2 c0 rest (Polynomial.X : Polynomial ℝ)).natDegree < S.card := by
      have hcard : S.card = 11 := by decide
      have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
      have hgp : (if p then beta1.evalCheb (Polynomial.X : Polynomial ℝ) else beta0.evalCheb Polynomial.X).natDegree ≤ 4 := by
        cases p <;> exact le_trans (V5.natDegree_evalCheb_le _ hX) (by omega)
      have hsf : ∀ l, (sumFac p p (Polynomial.X : Polynomial ℝ) Polynomial.X l).natDegree ≤ 8 := fun l =>
        le_trans (natDegree_sumFac_le p p hX hX l) (by omega)
      have h1 : (sumSq1D (Polynomial.X : Polynomial ℝ) l1).natDegree ≤ 8 := le_trans (natDegree_sumSq1D_le hX) (by omega)
      have h2 : (sumSq1D (Polynomial.X : Polynomial ℝ) l2).natDegree ≤ 8 := le_trans (natDegree_sumSq1D_le hX) (by omega)
      have h1w : (1 - (Polynomial.X : Polynomial ℝ) * Polynomial.X).natDegree ≤ 2 :=
        natDegree_sub_le_of (by simp) (natDegree_mul_le_of hX hX)
      have hrem : (evalChebList (Polynomial.X : Polynomial ℝ) rest).natDegree ≤ 8 :=
        le_trans (natDegree_evalChebList_le (dx := 1) (maxn := 8) hX hrest_deg) (by omega)
      have hcA : (533040000000 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (533040000000 : ℝ)).natDegree ≤ 0; simp
      have hc4 : (4000 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (4000 : ℝ)).natDegree ≤ 0; simp
      have hc5 : (53304 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (53304 : ℝ)).natDegree ≤ 0; simp
      have hc0 : (c0 : Polynomial ℝ).natDegree ≤ 0 := by change (Polynomial.C (c0 : ℝ)).natDegree ≤ 0; simp
      have hsf_all : (sumFac p p (Polynomial.X : Polynomial ℝ) Polynomial.X A_fac_0 +
        sumFac p p Polynomial.X Polynomial.X A_fac_1 + sumFac p p Polynomial.X Polynomial.X A_fac_2 +
        sumFac p p Polynomial.X Polynomial.X A_fac_3 + sumFac p p Polynomial.X Polynomial.X A_fac_4 +
        sumFac p p Polynomial.X Polynomial.X A_fac_5 + sumFac p p Polynomial.X Polynomial.X A_fac_6 +
        sumFac p p Polynomial.X Polynomial.X A_fac_7 + sumFac p p Polynomial.X Polynomial.X A_fac_8 +
        sumFac p p Polynomial.X Polynomial.X A_fac_9 + sumFac p p Polynomial.X Polynomial.X A_fac_10).natDegree ≤ 8 :=
        natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
          (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of (natDegree_add_le_of
          (natDegree_add_le_of (natDegree_add_le_of (hsf _) (hsf _)) (hsf _)) (hsf _))
          (hsf _)) (hsf _)) (hsf _)) (hsf _)) (hsf _)) (hsf _)) (hsf _)
      have hd : (diffDiag p l1 l2 c0 rest (Polynomial.X : Polynomial ℝ)).natDegree ≤ 10 := by
        unfold diffDiag
        dsimp only
        refine natDegree_sub_le_of (natDegree_sub_le_of ?_ (natDegree_add_le_of ?_ ?_)) (natDegree_add_le_of ?_ (natDegree_add_le_of (le_trans hc0 (by omega)) (le_trans hrem (by omega))))
        · exact le_trans (natDegree_mul_le_of hcA hgp) (by omega)
        · exact le_trans (natDegree_mul_le_of hc4 (natDegree_mul_le_of hgp hgp)) (by omega)
        · exact le_trans (natDegree_mul_le_of hc5 hsf_all) (by omega)
        · exact natDegree_const_mul_le hc5 (natDegree_add_le_of (le_trans h1 (by omega)) (le_trans (natDegree_mul_le_of h1w h2) (by omega)))
      omega
    have hzero : ∀ z ∈ S, (diffDiag p l1 l2 c0 rest (Polynomial.X : Polynomial ℝ)).eval (z : ℝ) = 0 := by
      intro z hz
      have hz' : z ∈ ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List ℤ) := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hz
      rw [List.all_eq_true] at hgrid
      have hdz : diffDiag p l1 l2 c0 rest z = 0 := of_decide_eq_true (hgrid z hz')
      have hev := diffDiag_map (Polynomial.evalRingHom (z : ℝ)) p l1 l2 c0 rest Polynomial.X
      have hci := diffDiag_map (Int.castRingHom ℝ) p l1 l2 c0 rest z
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, eq_intCast] at hev hci
      rw [hev, ← hci, hdz, Int.cast_zero]
    have hall := poly_eq_zero_of_eval_zero_on_finset (diffDiag p l1 l2 c0 rest Polynomial.X) S hdeg hzero w
    have hev := diffDiag_map (Polynomial.evalRingHom w) p l1 l2 c0 rest Polynomial.X
    simpa using hev.symm.trans hall
  unfold diffDiag at hvan
  have hs1 := sumSq1D_nonneg w l1
  have hs2 := sumSq1D_nonneg w l2
  have h1w : 0 ≤ 1 - w * w := by nlinarith
  have hrem := evalChebList_ge_zero c0 rest w hlo hhi hl1
  dsimp only
  nlinarith [mul_nonneg h1w hs2]

private lemma chk_g0_one : (10000000 : ℤ) ≤ beta0.c0 + beta0.c1 + beta0.c2 + beta0.c3 + beta0.c4 := by decide
private lemma chk_g1_one : (20000000 : ℤ) ≤ beta1.c0 + beta1.c1 + beta1.c2 + beta1.c3 + beta1.c4 := by decide

-- 3D block (0, 0) slice checks
set_option maxRecDepth 100000 in private lemma chk00_m5 : checkSymSlice blk00 (-5) = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_m4 : checkSymSlice blk00 (-4) = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_m3 : checkSymSlice blk00 (-3) = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_m2 : checkSymSlice blk00 (-2) = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_m1 : checkSymSlice blk00 (-1) = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_0  : checkSymSlice blk00 0 = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_p1 : checkSymSlice blk00 1 = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_p2 : checkSymSlice blk00 2 = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_p3 : checkSymSlice blk00 3 = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_p4 : checkSymSlice blk00 4 = true := by decide
set_option maxRecDepth 100000 in private lemma chk00_p5 : checkSymSlice blk00 5 = true := by decide
private lemma chk00_l1 : blk00.h0.a0 + blk00.h0.natAbsTail +
    (blk00.hr.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum ≤ 0 := by decide

-- 3D block (1, 1) slice checks
set_option maxRecDepth 100000 in private lemma chk11_m5 : checkSymSlice blk11 (-5) = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_m4 : checkSymSlice blk11 (-4) = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_m3 : checkSymSlice blk11 (-3) = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_m2 : checkSymSlice blk11 (-2) = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_m1 : checkSymSlice blk11 (-1) = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_0  : checkSymSlice blk11 0 = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_p1 : checkSymSlice blk11 1 = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_p2 : checkSymSlice blk11 2 = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_p3 : checkSymSlice blk11 3 = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_p4 : checkSymSlice blk11 4 = true := by decide
set_option maxRecDepth 100000 in private lemma chk11_p5 : checkSymSlice blk11 5 = true := by decide
private lemma chk11_l1 : blk11.h0.a0 + blk11.h0.natAbsTail +
    (blk11.hr.map fun e => (if e.1 = e.2.1 then (1 : ℤ) else 2) * e.2.2.natAbsSum).sum ≤ 0 := by decide

-- 3D block (0, 1) slice checks
set_option maxRecDepth 100000 in private lemma chk01_m5 : checkNSSlice blk01 (-5) = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_m4 : checkNSSlice blk01 (-4) = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_m3 : checkNSSlice blk01 (-3) = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_m2 : checkNSSlice blk01 (-2) = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_m1 : checkNSSlice blk01 (-1) = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_0  : checkNSSlice blk01 0 = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_p1 : checkNSSlice blk01 1 = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_p2 : checkNSSlice blk01 2 = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_p3 : checkNSSlice blk01 3 = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_p4 : checkNSSlice blk01 4 = true := by decide
set_option maxRecDepth 100000 in private lemma chk01_p5 : checkNSSlice blk01 5 = true := by decide
private lemma chk01_l1 : blk01.h0.a0 + blk01.h0.natAbsTail +
    (blk01.hr.map fun e => e.2.2.natAbsSum).sum ≤ 0 := by decide

-- ============================================================================
-- Section 9: Final assembly of the average coordination upper bound
-- ============================================================================

private noncomputable def Gpiece (pw : Bool × ℝ) : ℝ :=
  (if pw.1 then beta1.evalCheb pw.2 else beta0.evalCheb pw.2) / 10000000

private noncomputable def Fkernel (k : ℕ) (a b : Bool × ℝ) : ℝ :=
  if k = 0 then
    Gpiece a * Gpiece b / (6663 / 500 : ℝ) + sumFac a.1 b.1 a.2 b.2 A_fac_0 / (10000000 : ℝ) ^ 2
  else
    sumFac a.1 b.1 a.2 b.2 (A_fac k) / (10000000 : ℝ) ^ 2

private lemma sumFac_psd_real {ι : Type*} (S : Finset ι) (u : ι → Bool × ℝ)
    (l : List (V5 ℤ × V5 ℤ)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, sumFac (u i).1 (u j).1 (u i).2 (u j).2 l := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih =>
    simp only [sumFac, Finset.sum_add_distrib]
    have hsq : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
        (if (u i).1 then pair.2.evalCheb (u i).2 else pair.1.evalCheb (u i).2) *
        (if (u j).1 then pair.2.evalCheb (u j).2 else pair.1.evalCheb (u j).2) := by
      set v : ι → ℝ := fun i => if (u i).1 then pair.2.evalCheb (u i).2 else pair.1.evalCheb (u i).2
      have heq : ∑ i ∈ S, ∑ j ∈ S, v i * v j = (∑ i ∈ S, v i) * (∑ j ∈ S, v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [heq]
      exact mul_self_nonneg _
    linarith

private lemma sumFac_legendre_psd_real {ι : Type*} (S : Finset ι) (k : ℕ)
    (u : ι → Bool × ℝ) (w : ι → E3) (hw : ∀ i ∈ S, (w i) 0 ^ 2 + (w i) 1 ^ 2 + (w i) 2 ^ 2 = 1)
    (l : List (V5 ℤ × V5 ℤ)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, sumFac (u i).1 (u j).1 (u i).2 (u j).2 l *
      legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih =>
    have hsplit : ∀ i ∈ S, ∀ j ∈ S,
        sumFac (u i).1 (u j).1 (u i).2 (u j).2 (pair :: rest) *
          legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
        (if (u i).1 then pair.2.evalCheb (u i).2 else pair.1.evalCheb (u i).2) *
        (if (u j).1 then pair.2.evalCheb (u j).2 else pair.1.evalCheb (u j).2) *
          legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) +
        sumFac (u i).1 (u j).1 (u i).2 (u j).2 rest *
          legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
      intro i _ j _; simp only [sumFac]; ring
    have hrew : ∑ i ∈ S, ∑ j ∈ S, sumFac (u i).1 (u j).1 (u i).2 (u j).2 (pair :: rest) *
          legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) =
        (∑ i ∈ S, ∑ j ∈ S,
          (if (u i).1 then pair.2.evalCheb (u i).2 else pair.1.evalCheb (u i).2) *
          (if (u j).1 then pair.2.evalCheb (u j).2 else pair.1.evalCheb (u j).2) *
            legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2)) +
        ∑ i ∈ S, ∑ j ∈ S, sumFac (u i).1 (u j).1 (u i).2 (u j).2 rest *
          legendre k ((w i) 0 * (w j) 0 + (w i) 1 * (w j) 1 + (w i) 2 * (w j) 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => hsplit i hi j hj
    rw [hrew]
    have h1 := schoenberg_legendre_psd S k w hw
      (fun i => if (u i).1 then pair.2.evalCheb (u i).2 else pair.1.evalCheb (u i).2)
    linarith

private lemma Fkernel_sum_eq_fScaled (a b : Bool × ℝ) (t : ℝ) :
    (87333273600000000000000 : ℝ) *
      (∑ k ∈ Finset.range 11, Fkernel k a b * legendre k t) =
    fScaled a.1 b.1 t a.2 b.2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hL0 : leg256 0 t = (256 : ℝ) := rfl
  have hP0 := legendre_zero t
  have hP1 : legendre 1 t = leg256 1 t / 256 := by linarith [leg256_eq 1 (by omega) t]
  have hP2 : legendre 2 t = leg256 2 t / 256 := by linarith [leg256_eq 2 (by omega) t]
  have hP3 : legendre 3 t = leg256 3 t / 256 := by linarith [leg256_eq 3 (by omega) t]
  have hP4 : legendre 4 t = leg256 4 t / 256 := by linarith [leg256_eq 4 (by omega) t]
  have hP5 : legendre 5 t = leg256 5 t / 256 := by linarith [leg256_eq 5 (by omega) t]
  have hP6 : legendre 6 t = leg256 6 t / 256 := by linarith [leg256_eq 6 (by omega) t]
  have hP7 : legendre 7 t = leg256 7 t / 256 := by linarith [leg256_eq 7 (by omega) t]
  have hP8 : legendre 8 t = leg256 8 t / 256 := by linarith [leg256_eq 8 (by omega) t]
  have hP9 : legendre 9 t = leg256 9 t / 256 := by linarith [leg256_eq 9 (by omega) t]
  have hP10 : legendre 10 t = leg256 10 t / 256 := by linarith [leg256_eq 10 (by omega) t]
  unfold Fkernel Gpiece fScaled A_fac
  simp only [Nat.reduceEqDiff, ↓reduceIte, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hL0]
  cases a.1 <;> cases b.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private lemma sumFac_swap_bool (w1 w2 : ℝ) (l : List (V5 ℤ × V5 ℤ)) :
    sumFac true false w1 w2 l = sumFac false true w2 w1 l := by
  induction l with
  | nil => simp [sumFac]
  | cons pair rest ih => simp only [sumFac, ih]; ring

private lemma fScaled_swap_10 (t w1 w2 : ℝ) :
    fScaled true false t w1 w2 = fScaled false true t w2 w1 := by
  unfold fScaled
  simp only [Bool.false_eq_true, ↓reduceIte, sumFac_swap_bool]
  ring

private lemma Fkernel_off_diag_le_zero (u1 u2 t : ℝ)
    (hu1a : -1 ≤ u1) (hu1b : u1 ≤ 1) (hu2a : -1 ≤ u2) (hu2b : u2 ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ (4 - 2 * u1 - 2 * u2 - u1 * u2) / 8) :
    let a : Bool × ℝ := if u1 ≤ 0 then (false, 2 * u1 + 1) else (true, 2 * u1 - 1)
    let b : Bool × ℝ := if u2 ≤ 0 then (false, 2 * u2 + 1) else (true, 2 * u2 - 1)
    ∑ k ∈ Finset.range 11, Fkernel k a b * legendre k t ≤ 0 := by
  intro a b
  have ht_le_one : t ≤ 1 := by
    have hIc : (4 - 2 * u1 - 2 * u2 - u1 * u2) / 8 ≤ 1 := by
      have : (u1 + 2) * (u2 + 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hscale : (0 : ℝ) < 87333273600000000000000 := by norm_num
  suffices h : fScaled a.1 b.1 t a.2 b.2 ≤ 0 by
    rw [← Fkernel_sum_eq_fScaled] at h
    exact nonpos_of_mul_nonpos_right h hscale
  by_cases h1 : u1 ≤ 0 <;> by_cases h2 : u2 ≤ 0
  · simp only [a, b, h1, h2, ↓reduceIte]
    have hs2 : 0 ≤ (23 : ℝ) - 3 * (2 * u1 + 1) - 3 * (2 * u2 + 1) - (2 * u1 + 1) * (2 * u2 + 1) - 32 * t := by
      linarith
    exact symBlock_fScaled_le_zero blk00 chk00_m5 chk00_m4 chk00_m3 chk00_m2 chk00_m1 chk00_0
      chk00_p1 chk00_p2 chk00_p3 chk00_p4 chk00_p5 chk00_l1
      t (2 * u1 + 1) (2 * u2 + 1) ht1 ht_le_one hs2 (by linarith) (by linarith) (by linarith) (by linarith)
  · simp only [a, b, h1, h2, ↓reduceIte]
    have hs2 : 0 ≤ (17 : ℝ) - 5 * (2 * u1 + 1) - 3 * (2 * u2 - 1) - (2 * u1 + 1) * (2 * u2 - 1) - 32 * t := by
      linarith
    exact nsBlock_fScaled_le_zero blk01 chk01_m5 chk01_m4 chk01_m3 chk01_m2 chk01_m1 chk01_0
      chk01_p1 chk01_p2 chk01_p3 chk01_p4 chk01_p5 chk01_l1
      t (2 * u1 + 1) (2 * u2 - 1) ht1 ht_le_one hs2 (by linarith) (by linarith) (by linarith) (by linarith)
  · simp only [a, b, h1, h2, ↓reduceIte]
    rw [fScaled_swap_10]
    have hs2 : 0 ≤ (17 : ℝ) - 5 * (2 * u2 + 1) - 3 * (2 * u1 - 1) - (2 * u2 + 1) * (2 * u1 - 1) - 32 * t := by
      linarith
    exact nsBlock_fScaled_le_zero blk01 chk01_m5 chk01_m4 chk01_m3 chk01_m2 chk01_m1 chk01_0
      chk01_p1 chk01_p2 chk01_p3 chk01_p4 chk01_p5 chk01_l1
      t (2 * u2 + 1) (2 * u1 - 1) ht1 ht_le_one hs2 (by linarith) (by linarith) (by linarith) (by linarith)
  · simp only [a, b, h1, h2, ↓reduceIte]
    have hs2 : 0 ≤ (7 : ℝ) - 5 * (2 * u1 - 1) - 5 * (2 * u2 - 1) - (2 * u1 - 1) * (2 * u2 - 1) - 32 * t := by
      linarith
    exact symBlock_fScaled_le_zero blk11 chk11_m5 chk11_m4 chk11_m3 chk11_m2 chk11_m1 chk11_0
      chk11_p1 chk11_p2 chk11_p3 chk11_p4 chk11_p5 chk11_l1
      t (2 * u1 - 1) (2 * u2 - 1) ht1 ht_le_one hs2 (by linarith) (by linarith) (by linarith) (by linarith)

private lemma Fkernel_diag_le_Gpiece (p : Bool) (w : ℝ) (hlo : -1 ≤ w) (hhi : w ≤ 1) :
    ∑ k ∈ Finset.range 11, Fkernel k (p, w) (p, w) ≤ Gpiece (p, w) := by
  have hsum : (5330400000000000000 : ℝ) * (∑ k ∈ Finset.range 11, Fkernel k (p, w) (p, w)) =
      (4000 : ℝ) * ((if p then beta1.evalCheb w else beta0.evalCheb w) *
                    (if p then beta1.evalCheb w else beta0.evalCheb w)) +
      (53304 : ℝ) * (
        sumFac p p w w A_fac_0 + sumFac p p w w A_fac_1 + sumFac p p w w A_fac_2 +
        sumFac p p w w A_fac_3 + sumFac p p w w A_fac_4 + sumFac p p w w A_fac_5 +
        sumFac p p w w A_fac_6 + sumFac p p w w A_fac_7 + sumFac p p w w A_fac_8 +
        sumFac p p w w A_fac_9 + sumFac p p w w A_fac_10) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold Fkernel Gpiece A_fac
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hG : (5330400000000000000 : ℝ) * Gpiece (p, w) =
      (533040000000 : ℝ) * (if p then beta1.evalCheb w else beta0.evalCheb w) := by
    unfold Gpiece; cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hpos : (0 : ℝ) < 5330400000000000000 := by norm_num
  have hineq : (5330400000000000000 : ℝ) * (∑ k ∈ Finset.range 11, Fkernel k (p, w) (p, w)) ≤
      (5330400000000000000 : ℝ) * Gpiece (p, w) := by
    rw [hsum, hG]
    cases p
    · exact diag_ineq_real false l1_0_vecs l2_0_vecs rem_l0_c0 rem_l0_rest chk_diag0_grid chk_diag0_l1
        (by intro q hq; simp [rem_l0_rest] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        w hlo hhi
    · exact diag_ineq_real true l1_1_vecs l2_1_vecs rem_l1_c0 rem_l1_rest chk_diag1_grid chk_diag1_l1
        (by intro q hq; simp [rem_l1_rest] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        w hlo hhi
  exact le_of_mul_le_mul_left hineq hpos

private theorem main_bound : ∃ B : ℚ, B ≤ 13326 / 1000 ∧
    ∀ (n : ℕ) (c : Fin n → E3) (r : Fin n → ℝ), IsPacking c r → (twiceContacts c r : ℝ) ≤ B * n := by
  refine ⟨6663 / 500, by norm_num, ?_⟩
  intro n c r hp
  have hBcast : ((6663 / 500 : ℚ) : ℝ) = (6663 / 500 : ℝ) := by norm_num
  rw [hBcast]
  let G0 : ℝ → ℝ := fun w => beta0.evalCheb w / 10000000
  let G1 : ℝ → ℝ := fun w => beta1.evalCheb w / 10000000
  let g : ℝ → ℝ := fun ρ =>
    if ρ < 1 / 3 then 0
    else
      let u := if ρ ≤ 3 then 2 * (ρ - 1) / (ρ + 1) else 1
      if u ≤ 0 then G0 (2 * u + 1) else G1 (2 * u - 1)
  have hG0_one : 1 ≤ G0 1 := by
    simp only [G0, V5.evalCheb, cheb_one, mul_one]
    have h : (10000000 : ℝ) ≤ (beta0.c0 : ℝ) + (beta0.c1 : ℝ) + (beta0.c2 : ℝ) + (beta0.c3 : ℝ) + (beta0.c4 : ℝ) := by
      exact_mod_cast chk_g0_one
    linarith
  have hG1_one : 2 ≤ G1 1 := by
    simp only [G1, V5.evalCheb, cheb_one, mul_one]
    have h : (20000000 : ℝ) ≤ (beta1.c0 : ℝ) + (beta1.c1 : ℝ) + (beta1.c2 : ℝ) + (beta1.c3 : ℝ) + (beta1.c4 : ℝ) := by
      exact_mod_cast chk_g1_one
    linarith
  have hpair : ∀ x > 0, 2 ≤ g x + g x⁻¹ :=
    pair_ge_two_2piece G0 G1 hG1_one hG0_one pair_ineq_real
  refine avg_kiss_bound hp g (6663 / 500 : ℝ) hpair ?_
  intro i
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
    j ≠ i ∧ (Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j)).Nonempty
  set Sge : Finset (Fin n) := S.filter fun j => 1 / 3 ≤ r j / r i
  have hsum_eq : ∑ j ∈ S, g (r j / r i) = ∑ j ∈ Sge, g (r j / r i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) ?_
    intro j hjS hjnot
    simp only [Sge, Finset.mem_filter, not_and, not_le] at hjnot
    have hlt : r j / r i < 1 / 3 := hjnot hjS
    simp only [g, hlt, ↓reduceIte]
  rw [hsum_eq]
  let ucoord : Fin n → ℝ := fun j =>
    let ρ := r j / r i
    if ρ ≤ 3 then 2 * (ρ - 1) / (ρ + 1) else 1
  let pw : Fin n → Bool × ℝ := fun j =>
    let u := ucoord j
    if u ≤ 0 then (false, 2 * u + 1) else (true, 2 * u - 1)
  let wvec : Fin n → E3 := fun j => (r j + r i)⁻¹ • (c j - c i)
  have hg_eq : ∀ j ∈ Sge, g (r j / r i) = Gpiece (pw j) := by
    intro j hj
    have hge : 1 / 3 ≤ r j / r i := (Finset.mem_filter.mp hj).2
    have hnot : ¬ (r j / r i < 1 / 3) := by linarith
    simp only [g, hnot, ↓reduceIte, Gpiece, pw, ucoord, G0, G1]
    by_cases hle : (if r j / r i ≤ 3 then 2 * (r j / r i - 1) / (r j / r i + 1) else 1) ≤ 0
    · simp [hle]
    · simp [hle]
  rw [Finset.sum_congr rfl hg_eq]
  refine sdp_local_sum_le Sge 10 (6663 / 500 : ℝ) (by norm_num) Gpiece Fkernel legendre pw wvec
    legendre_zero (fun k hk => legendre_one k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ?_ ?_ ?_ ?_ ?_
  · -- hF0: (∑ Gpiece)^2 / B ≤ ∑ ∑ Fkernel 0
    have hrew : ∑ j1 ∈ Sge, ∑ j2 ∈ Sge, Fkernel 0 (pw j1) (pw j2) =
        (∑ j ∈ Sge, Gpiece (pw j)) ^ 2 / (6663 / 500 : ℝ) +
        (∑ j1 ∈ Sge, ∑ j2 ∈ Sge, sumFac (pw j1).1 (pw j2).1 (pw j1).2 (pw j2).2 A_fac_0) / (10000000 : ℝ) ^ 2 := by
      simp only [Fkernel, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_div]
      congr 1
      have hsq : ∑ j1 ∈ Sge, ∑ j2 ∈ Sge, Gpiece (pw j1) * Gpiece (pw j2) =
          (∑ j ∈ Sge, Gpiece (pw j)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => by rw [Finset.mul_sum]
      rw [← hsq]
    rw [hrew]
    have hpsd := sumFac_psd_real Sge pw A_fac_0
    have hdiv : 0 ≤ (∑ j1 ∈ Sge, ∑ j2 ∈ Sge, sumFac (pw j1).1 (pw j2).1 (pw j1).2 (pw j2).2 A_fac_0) / (10000000 : ℝ) ^ 2 :=
      div_nonneg hpsd (by positivity)
    linarith
  · -- hFk: k ≠ 0 PSD
    intro k hk hkne
    have hw : ∀ j ∈ Sge, (wvec j) 0 ^ 2 + (wvec j) 1 ^ 2 + (wvec j) 2 ^ 2 = 1 := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      have hd : dist (c j) (c i) = r j + r i := by
        rw [dist_comm, add_comm]; exact dist_eq_of_touching hp hjS.1.symm hjS.2
      have hnorm : ‖wvec j‖ = 1 := by
        simp only [wvec, norm_smul, Real.norm_of_nonneg (show 0 ≤ (r j + r i)⁻¹ by have := hp.1 i; have := hp.1 j; positivity),
                   ← dist_eq_norm, hd]
        exact inv_mul_cancel₀ (by have := hp.1 i; have := hp.1 j; positivity)
      rw [← e3_norm_sq, hnorm, one_pow]
    have hrew : ∑ j1 ∈ Sge, ∑ j2 ∈ Sge,
          Fkernel k (pw j1) (pw j2) * legendre k ((wvec j1) 0 * (wvec j2) 0 + (wvec j1) 1 * (wvec j2) 1 + (wvec j1) 2 * (wvec j2) 2) =
        (∑ j1 ∈ Sge, ∑ j2 ∈ Sge,
          sumFac (pw j1).1 (pw j2).1 (pw j1).2 (pw j2).2 (A_fac k) *
            legendre k ((wvec j1) 0 * (wvec j2) 0 + (wvec j1) 1 * (wvec j2) 1 + (wvec j1) 2 * (wvec j2) 2)) / (10000000 : ℝ) ^ 2 := by
      simp only [Fkernel, hkne, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew]
    exact div_nonneg (sumFac_legendre_psd_real Sge k pw wvec hw (A_fac k)) (by positivity)
  · -- hf_off: off-diagonal f ≤ 0
    intro j1 hj1 j2 hj2 hne
    have hj1S := (Finset.mem_filter.mp hj1).1
    have hj1ge := (Finset.mem_filter.mp hj1).2
    have hj2S := (Finset.mem_filter.mp hj2).1
    have hj2ge := (Finset.mem_filter.mp hj2).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj1S hj2S
    have hd1 : dist (c j1) (c i) = r j1 + r i := by
      rw [dist_comm, add_comm]; exact dist_eq_of_touching hp hj1S.1.symm hj1S.2
    have hd2 : dist (c j2) (c i) = r j2 + r i := by
      rw [dist_comm, add_comm]; exact dist_eq_of_touching hp hj2S.1.symm hj2S.2
    have hd12 : r j1 + r j2 ≤ dist (c j1) (c j2) :=
      dist_ge_of_disjoint_ball (hp.1 j1) (hp.1 j2) (hp.2 j1 j2 hne)
    obtain ⟨_, _, ht_lo, ht_hi⟩ := ip_bound_of_tangent (hp.1 i) (hp.1 j1) (hp.1 j2) hd1 hd2 hd12
    obtain ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩, hic⟩ := ip_clamp_le hj1ge hj2ge
    exact Fkernel_off_diag_le_zero (ucoord j1) (ucoord j2)
      ((wvec j1) 0 * (wvec j2) 0 + (wvec j1) 1 * (wvec j2) 1 + (wvec j1) 2 * (wvec j2) 2)
      hu1a hu1b hu2a hu2b ht_lo (le_trans ht_hi hic)
  · -- hf_diag: diagonal f(1) ≤ G
    intro j hj
    have hjge := (Finset.mem_filter.mp hj).2
    obtain ⟨⟨hua, hub⟩, _, _⟩ := ip_clamp_le hjge hjge
    have hw_bounds : -1 ≤ (pw j).2 ∧ (pw j).2 ≤ 1 := by
      simp only [pw]
      split_ifs with hle <;> exact ⟨by linarith, by linarith⟩
    exact Fkernel_diag_le_Gpiece (pw j).1 (pw j).2 hw_bounds.1 hw_bounds.2
  · -- hw: unit sphere
    intro j hj
    have hjS := (Finset.mem_filter.mp hj).1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
    have hd : dist (c j) (c i) = r j + r i := by
      rw [dist_comm, add_comm]; exact dist_eq_of_touching hp hjS.1.symm hjS.2
    have hnorm : ‖wvec j‖ = 1 := by
      simp only [wvec, norm_smul, Real.norm_of_nonneg (show 0 ≤ (r j + r i)⁻¹ by have := hp.1 i; have := hp.1 j; positivity),
                 ← dist_eq_norm, hd]
      exact inv_mul_cancel₀ (by have := hp.1 i; have := hp.1 j; positivity)
    rw [← e3_norm_sq, hnorm, one_pow]

end BallPackingAvgCoord

theorem OMA.solution : type_of% @OMA.S_ball_packing_average_coordination_upper_bound.main :=
  BallPackingAvgCoord.main_bound
