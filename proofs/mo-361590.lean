import OMAStatements.S_mo_361590
import Mathlib

open OMA.S_mo_361590 SemidiskOpt ApertureBounds ApertureEncoding Containers
open Set Real
open scoped InnerProductSpace

noncomputable section

private lemma q0 {t : ℝ} (_ht : 0 ≤ t) (hd : t^2 + 2*t ≤ 1) :
    t ≤ 1/2 := by nlinarith [sq_nonneg t]

private def q1 : ℝ := √2 - 1

private lemma q2 : 0 ≤ q1 := by
  unfold q1
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

private lemma q3 : q1^2 + 2*q1 = 1 := by
  unfold q1
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private lemma q4 : angle q1 = 2*π := by
  have hb := q0 q2 q3.le
  have h := Real.two_mul_arctan (show -1 < q1 by linarith [q2])
    (show q1 < 1 by linarith)
  have he : (2*q1) / (1 - q1^2) = 1 := by
    apply (div_eq_iff (show 1 - q1^2 ≠ 0 by nlinarith [q3])).2
    nlinarith [q3]
  rw [he, Real.arctan_one] at h
  unfold angle
  linarith

private lemma q5 {t : ℝ} (ht : 0 ≤ t) (hd : t^2 + 2*t ≤ 1) :
    0 ≤ angle t ∧ angle t ≤ 2*π := by
  have htf : t ≤ q1 := by
    by_contra! h
    nlinarith [q3, mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg ht q2)]
  constructor
  · exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr ht)
  · rw [← q4]
    exact mul_le_mul_of_nonneg_left (Real.arctan_mono htf) (by norm_num)

private lemma q6 (t : ℝ) :
    cos (2 * arctan t) = (1-t^2)/(1+t^2) ∧
      sin (2 * arctan t) = (t+t)/(1+t^2) := by
  constructor
  · rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring_nf
    field_simp
    ring
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hp : 0 < 1+t^2 := by positivity
    have hs := Real.sq_sqrt hp.le
    have hn := (Real.sqrt_pos.2 hp).ne'
    field_simp
    nlinarith [congrArg (fun x : ℝ => (t+t)*x) hs]

private lemma q7 (t : ℝ) (k : ℕ) :
    peval t (numerators k).1 = (1+t^2)^k * cos (k*(2*arctan t)) ∧
      peval t (numerators k).2 = (1+t^2)^k * sin (k*(2*arctan t)) := by
  induction k with
  | zero => simp [numerators, peval]
  | succ k ih =>
    obtain ⟨hc, hs⟩ := ih
    obtain ⟨hcos, hsin⟩ := q6 t
    have hn : (1+t^2) ≠ 0 := by positivity
    unfold peval at hc hs
    simp only [numerators, peval, map_mul, map_sub, map_add, map_one, map_pow,
      Polynomial.aeval_X, hc, hs, Nat.cast_succ, add_mul, one_mul, pow_succ,
      Real.cos_add, Real.sin_add, hcos, hsin]
    constructor <;> field_simp

private lemma q8 (t : ℝ) :
    peval t (numerators 4).1 = (1+t^2)^4 * cos (angle t/2) ∧
      peval t (numerators 4).2/(1+t^2)^4 = sin (angle t/2) ∧
      peval t (numerators 8).2/(1+t^2)^8 = sin (angle t) := by
  obtain ⟨h4c,h4s⟩ := q7 t 4
  have h8 := (q7 t 8).2
  have hn : (1+t^2) ≠ 0 := by positivity
  norm_num at h4c h4s h8
  have h4 : 4*(2*arctan t) = angle t/2 := by unfold angle; ring
  have h8' : 8*(2*arctan t) = angle t := by unfold angle; ring
  rw [h4] at h4c h4s
  rw [h8'] at h8
  exact ⟨h4c, by rw [h4s]; field_simp, by rw [h8]; field_simp⟩

private lemma q9 {z q D : ℝ} (hD : 0 ≤ D) :
    sectorTest z q D ↔ q * √D ≤ z := by
  have hs := Real.sq_sqrt hD
  have hh : (q * √D)^2 = q^2 * D := by rw [mul_pow, hs]
  simp only [sectorTest, ← hh]
  have hpos : 0 ≤ q → 0 ≤ q * √D := fun h => mul_nonneg h (sqrt_nonneg _)
  have hneg : q ≤ 0 → q * √D ≤ 0 := fun h => mul_nonpos_of_nonpos_of_nonneg h (sqrt_nonneg _)
  constructor
  · rintro (⟨hq,hz,h⟩ | ⟨hq,hz | h⟩)
    · exact (sq_le_sq₀ (hpos hq) hz).mp h
    · exact (hneg hq).trans hz
    · by_cases hz : 0 ≤ z
      · exact (hneg hq).trans hz
      · have hh' : (-z)^2 ≤ (-(q * √D))^2 := by simpa only [neg_sq] using h
        exact neg_le_neg_iff.mp ((sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hz))
          (neg_nonneg.mpr (hneg hq))).mp hh')
  · intro h
    by_cases hq : 0 ≤ q
    · exact Or.inl ⟨hq,(hpos hq).trans h,(sq_le_sq₀ (hpos hq) ((hpos hq).trans h)).mpr h⟩
    · right
      refine ⟨le_of_not_ge hq, ?_⟩
      by_cases hz : 0 ≤ z
      · exact Or.inl hz
      · right
        simpa only [neg_sq] using (sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hz))
          (neg_nonneg.mpr (hneg (le_of_not_ge hq)))).mpr (neg_le_neg h)

private lemma q10 (s : ShapeCost) (p : Pose) (x : Point) :
    polyContains s p x ↔ contains s p x := by
  have hd : 0 < (1+p.t^2)^4 := by positivity
  have hn : 0 ≤ normSq p x := by unfold normSq; positivity
  unfold polyContains contains
  rw [(q8 p.t).1]
  refine and_congr_right fun _ => ?_
  cases s <;> simp only [isSegment, Bool.false_eq_true, if_true, if_false, q9 hn] <;>
    conv_rhs => rw [← mul_le_mul_iff_right₀ hd]
  all_goals ring_nf

private lemma q11 (s a : ShapeCost) (S : Finset Point) (p : Pose) :
    polyFeasible s a S p ↔ allowed s a p ∧ feasible a S p := by
  simp only [polyFeasible, feasible, q10]

private def q12 (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * x^(2*i+1) / (2*(i:ℝ)+1)

private lemma q13 (k : ℕ) (x : ℝ) :
    (upperPolynomial k).eval₂ (algebraMap ℚ ℝ) x = 16 * q12 (2*k+1) x := by
  rw [upperPolynomial, q12, Finset.mul_sum]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, map_div₀, map_mul,
    map_pow, map_neg, map_one, map_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i hi
  simp
  ring

private lemma q14 (n : ℕ) (x : ℝ) :
    HasDerivAt (q12 n) (∑ i ∈ Finset.range n, (-(x^2))^i) x := by
  induction n with
  | zero =>
    rw [show q12 0 = fun _ => 0 by ext y; simp [q12], Finset.sum_range_zero]
    exact hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    rw [show q12 (n+1) = fun y => q12 n y + (-1:ℝ)^n * y^(2*n+1) / (2*(n:ℝ)+1) by
      ext y
      simp only [q12, Finset.sum_range_succ], Finset.sum_range_succ]
    have h := (((hasDerivAt_id x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const (2*(n:ℝ)+1)
    have he : (-1:ℝ)^n * ((2*n+1:ℕ) * x^(2*n+1-1) * 1) / (2*(n:ℝ)+1) =
        (-(x^2))^n := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        mul_one, pow_mul]
      rw [show -(x^2) = (-1)*(x^2) by ring, mul_pow]
      field_simp
    simp only [id_eq, Pi.pow_apply] at h
    rw [he] at h
    exact ih.fun_add h

-- The derivative of the alternating sum differs from the arctangent derivative by one geometric remainder.
private lemma q15 (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => q12 (2*k+1) y - arctan y)
      (x^(4*k+2)/(1+x^2)) x := by
  have hp : 0 < 1+x^2 := by positivity
  have hg := geom_sum_mul (-(x^2)) (2*k+1)
  have he : (-(x^2))^(2*k+1) = -x^(4*k+2) := by
    rw [show 4*k+2 = 2*(2*k+1) by omega, pow_mul]
    exact (show Odd (2*k+1) from ⟨k, rfl⟩).neg_pow _
  rw [he] at hg
  have hh : (∑ i ∈ Finset.range (2*k+1), (-(x^2))^i) * (1+x^2) =
      1+x^(4*k+2) := by linarith
  apply (eq_div_iff hp.ne').2 at hh
  have he' : (∑ i ∈ Finset.range (2*k+1), (-(x^2))^i) - 1/(1+x^2) =
      x^(4*k+2)/(1+x^2) := by rw [hh, ← sub_div]; ring_nf
  rw [← he']
  exact (q14 (2*k+1) x).sub (Real.hasDerivAt_arctan x)

private lemma q16 (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 16 * q12 (2*k+1) t - angle t ∧
      16 * q12 (2*k+1) t - angle t ≤ 16 * t^(4*k+3) := by
  let f := fun y : ℝ => q12 (2*k+1) y - arctan y
  have hd (x : ℝ) : HasDerivAt f (x^(4*k+2)/(1+x^2)) x := q15 k x
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hzero : f 0 = 0 := by simp [f, q12, Real.arctan_zero]
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hf.continuous.continuousOn
    hf.differentiableOn (fun x hx => by
      rw [(hd x).deriv]
      have hx' : 0 ≤ x := interior_subset hx
      positivity)
  have hg (x : ℝ) : HasDerivAt (fun y => y^(4*k+3) - f y)
      (((4*k+3:ℕ):ℝ)*x^(4*k+2) - x^(4*k+2)/(1+x^2)) x := by
    have hh := ((hasDerivAt_id x).fun_pow (4*k+3)).fun_sub (hd x)
    simpa only [show 4*k+3-1 = 4*k+2 by omega, mul_one, id_eq] using hh
  have hg' : Differentiable ℝ (fun y => y^(4*k+3) - f y) := fun x => (hg x).differentiableAt
  have hm' := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hg'.continuous.continuousOn
    hg'.differentiableOn (fun x hx => by
      rw [(hg x).deriv, sub_nonneg]
      have hx' : 0 ≤ x := interior_subset hx
      calc
        _ ≤ x^(4*k+2) := div_le_self (by positivity) (by nlinarith [sq_nonneg x])
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ 4*k+3 by omega)))
  have hzeroMem : (0:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr le_rfl
  have htMem : t ∈ Ici (0:ℝ) := mem_Ici.mpr ht
  have h1 := hm hzeroMem htMem ht
  have h2 := hm' hzeroMem htMem ht
  change (0:ℝ)^(4*k+3) - f 0 ≤ t^(4*k+3) - f t at h2
  rw [hzero] at h1 h2
  simp only [zero_pow (by omega : 4*k+3 ≠ 0), sub_zero] at h2
  change 0 ≤ q12 (2*k+1) t - arctan t at h1
  change 0 ≤ t^(4*k+3) - (q12 (2*k+1) t - arctan t) at h2
  unfold angle
  constructor <;> linarith

private lemma q17 {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2) :
    8*t ≤ angle t ∧ angle t ≤ 16*t := by
  have h := q16 0 ht
  norm_num [q12, Finset.sum_range_succ] at h
  have ht2 : t^2 ≤ 1/4 := by nlinarith
  have ht3 := mul_le_mul_of_nonneg_left ht2 ht
  constructor <;> nlinarith only [h.1, h.2, ht3, ht]

private lemma q18 (k : ℕ) : (upperPolynomial k).natDegree ≤ 4*k+1 := by
  unfold upperPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi; omega)

private lemma q19 {S : Set Plane} {c : Plane} (ho : Oriented S c) :
    c ∉ interior (convexHull ℝ S) := by
  obtain ⟨u, hu, hs⟩ := ho
  let l : Plane →L[ℝ] ℝ := innerSL ℝ u
  have hsub : convexHull ℝ S ⊆ {x | l x ≤ l c} := by
    refine convexHull_min (fun x hx => ?_) (convex_halfSpace_le l.toLinearMap.isLinear _)
    have h := hs x hx
    rw [inner_sub_right] at h
    exact sub_nonpos.mp h
  intro hi
  obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let d := e / (2 * ‖u‖)
  have hd : 0 < d := by dsimp [d]; positivity
  have hx : c + d • u ∈ Metric.ball c e := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd]
    dsimp [d]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2*‖u‖)).2
    nlinarith [mul_pos he hn]
  have h := hsub (hb hx)
  change l (c + d • u) ≤ l c at h
  rw [map_add, map_smul] at h
  have hp : 0 < l u := real_inner_self_pos.mpr hu
  exact (not_le_of_gt (mul_pos hd hp)) (by simpa using h)

-- Projection onto the hull gives a supporting direction at each projected exterior point.
private lemma q20 (S : Finset Plane) (hS : S.Nonempty) (c : Plane) :
    ∃ b ∈ convexHull ℝ (S : Set Plane),
      ∀ x ∈ convexHull ℝ (S : Set Plane), ⟪c-b,x-b⟫_ℝ ≤ 0 := by
  have hn : (convexHull ℝ (S : Set Plane)).Nonempty := (show (S : Set Plane).Nonempty from hS).convexHull
  have hc := (S.finite_toSet.isCompact_convexHull ℝ).isComplete
  have hv := convex_convexHull ℝ (S : Set Plane)
  obtain ⟨b, hb, hm⟩ := exists_norm_eq_iInf_of_complete_convex hn hc hv c
  exact ⟨b, hb, (norm_eq_iInf_iff_real_inner_le_zero hv hb).mp hm⟩

private lemma q21 (S : Finset Plane) (hS : S.Nonempty) (c : Plane) :
    Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane)) := by
  refine ⟨q19, fun hc => ?_⟩
  let K := convexHull ℝ (S : Set Plane)
  by_cases hcK : c ∈ K
  · have hv : Convex ℝ K := convex_convexHull _ _
    by_cases hi : (interior K).Nonempty
    · obtain ⟨l, hl, hs⟩ := geometric_hahn_banach_of_nonempty_interior_point hv hc hi
      let e := InnerProductSpace.toDual ℝ Plane
      refine ⟨e.symm l, fun h => hl (by simpa using congrArg e h), fun x hx => ?_⟩
      rw [InnerProductSpace.toDual_symm_apply, map_sub, sub_nonpos]
      exact hs x (subset_convexHull ℝ _ hx)
    · let A := affineSpan ℝ K
      have ha : A ≠ ⊤ := mt hv.interior_nonempty_iff_affineSpan_eq_top.mpr hi
      have hcA : c ∈ A := subset_affineSpan ℝ K hcK
      have hd : A.direction ≠ ⊤ :=
        mt (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c, hcA⟩).mp ha
      obtain ⟨u, hu, hu0⟩ := A.direction.orthogonal.ne_bot_iff.mp
        (mt Submodule.orthogonal_eq_bot_iff.mp hd)
      refine ⟨u, hu0, fun x hx => le_of_eq ?_⟩
      exact (A.direction.mem_orthogonal' u).mp hu _
        (A.vsub_mem_direction (subset_affineSpan ℝ K (subset_convexHull ℝ _ hx)) hcA)
  · obtain ⟨b, hb, hs⟩ := q20 S hS c
    refine ⟨c-b, sub_ne_zero.mpr (fun e => hcK (e ▸ hb)), fun x hx => ?_⟩
    rw [show x-c = (x-b)-(c-b) by abel, inner_sub_right]
    exact sub_nonpos.mpr ((hs x (subset_convexHull ℝ _ hx)).trans real_inner_self_nonneg)

private lemma q22 (S : Finset Plane) (hS : S.Nonempty) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)),
      Encloses (S : Set Plane) b (radius S hS b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hS b ≤ r := by
  let K := convexHull ℝ (S : Set Plane)
  have hK : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hF : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (fun z hz =>
      hK.isClosed.closure_eq ▸ (frontier_subset_closure hz : z ∈ closure K))
  have hne : (frontier K).Nonempty := nonempty_frontier_iff.mpr
    ⟨(show (S : Set Plane).Nonempty from hS).convexHull, fun h => NormedSpace.unbounded_univ ℝ Plane (h ▸ hK.isBounded)⟩
  have hcont : Continuous (radius S hS) := by
    have he : radius S hS = S.sup' hS (fun x c => dist c x) := by
      funext c
      simp [radius, Finset.sup'_apply]
    rw [he]
    exact Continuous.finset_sup' hS fun x _ => continuous_id.dist (continuous_const (y := x))
  obtain ⟨b, hb, hm⟩ := hF.exists_isMinOn hne hcont.continuousOn
  have hor (z : Plane) (hz : z ∈ frontier K) : Oriented (S : Set Plane) z :=
    (q21 S hS z).mpr hz.2
  refine ⟨b, hb, ⟨hor b hb, fun x hx => Finset.le_sup' (dist b) hx⟩, ?_⟩
  intro c r hc
  by_cases hcK : c ∈ K
  · have hcF : c ∈ frontier K :=
      ⟨subset_closure hcK, q19 hc.1⟩
    exact (hm hcF).trans (Finset.sup'_le _ _ fun x hx => hc.2 x hx)
  · obtain ⟨d, hd, hp⟩ := q20 S hS c
    have dF : d ∈ frontier K := ⟨subset_closure hd, q19
      ⟨c-d, sub_ne_zero.mpr (fun e => hcK (e ▸ hd)),
        fun x hx => hp x (subset_convexHull ℝ _ hx)⟩⟩
    refine (hm dF).trans (Finset.sup'_le _ _ fun x hx => ?_)
    refine le_trans ?_ (hc.2 x hx)
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev d x, show c-x = (c-d)-(x-d) by abel,
      norm_sub_sq_real (c-d) (x-d)]
    nlinarith [hp x (subset_convexHull ℝ _ hx), sq_nonneg ‖c-d‖]

private lemma q23 {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2*π) :
    a^3/64 ≤ a - sin a := by
  have hp := Real.pi_lt_four
  by_cases h : a ≤ π
  · have hs : a/π ≤ sin (a/2) := by
      have hh := Real.mul_le_sin (x := a/2) (by linarith) (by linarith)
      convert hh using 1
      ring
    have hs' : a/4 ≤ sin (a/2) := by
      apply le_trans _ hs
      exact div_le_div_of_nonneg_left ha Real.pi_pos hp.le
    have hc := Real.cos_le_one_sub_mul_cos_sq (x := a/2)
      (by rw [abs_of_nonneg (by linarith : 0 ≤ a/2)]; linarith)
    have hc' : a^2/32 ≤ 1 - cos (a/2) := by
      have hh : a^2/32 ≤ 2/π^2 * (a/2)^2 := by
        have hpp : 0 < π^2 := by positivity
        have hle : π^2 ≤ 16 := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp.le)]
        have hq : (a^2/32)*π^2 ≤ (a^2/32)*16 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        calc
          a^2/32 ≤ (2*(a/2)^2)/π^2 := (le_div_iff₀ hpp).2 (by linarith)
          _ = _ := by ring
      linarith
    have hprod := mul_le_mul hs' hc' (by positivity : 0 ≤ a^2/32)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ a/2) (by linarith))
    have hsin := Real.sin_le (show 0 ≤ a/2 by linarith)
    rw [show a = 2*(a/2) by ring, Real.sin_two_mul]
    nlinarith only [hprod, hsin]
  · have hs : sin a ≤ 0 := by
      have h' := Real.sin_nonneg_of_nonneg_of_le_pi (x := a-π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h'
      linarith
    have ha8 : a ≤ 8 := by linarith
    have hsq : a^2 ≤ 64 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha8)]
    nlinarith [mul_le_mul_of_nonneg_left hsq ha]

private lemma q24 {t : ℝ} (ht : 0 ≤ t) (hd : t^2+2*t ≤ 1) :
    8*t ≤ angle t ∧ angle t ≤ 16*t ∧
    t^3 ≤ angle t - sin (angle t) ∧ 0 ≤ sin (angle t/2) := by
  obtain ⟨hl,hu⟩ := q17 ht (q0 ht hd)
  obtain ⟨ha,hb⟩ := q5 ht hd
  refine ⟨hl,hu,?_,Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  have h := pow_le_pow_left₀ (show 0 ≤ 8*t by positivity) hl 3
  linarith [q23 ha hb, show (8*t)^3 = 512*t^3 by ring, pow_nonneg ht 3]

private lemma q25 (k : ℕ) (s : ShapeCost) (p : Pose) :
    polyValue k s p = cost s p +
      scale s p * (16 * q12 (2*k+1) p.t - angle p.t) := by
  obtain ⟨_,h4,h8⟩ := q8 p.t
  cases s <;> simp only [polyValue, cost, shapeFactor, q13, h4, h8] <;> ring

private lemma q26 (k : ℕ) (s : ShapeCost) (p : Pose)
    (hp : regularPose p) :
    0 ≤ cost s p ∧ cost s p ≤ polyValue k s p ∧
    polyValue k s p ≤ (1+error k)*cost s p := by
  obtain ⟨hr,_,ht,hd⟩ := hp
  obtain ⟨ha,_,hseg,hs⟩ := q24 ht hd
  have ht2 := q0 ht hd
  have ht3 : p.t^3 ≤ p.t := by
    let t := p.t
    change t^3 ≤ t
    have hsq : t^2 ≤ 1 := by nlinarith [sq_nonneg t, hd]
    nlinarith only [mul_le_mul_of_nonneg_left hsq ht]
  have hfac : p.t^3 ≤ shapeFactor s p.t (angle p.t) := by
    cases s <;> simp only [shapeFactor] <;> linarith
  have hscale : 0 ≤ scale s p := by
    cases s <;> simp only [scale, isArea, Bool.false_eq_true, if_true, if_false] <;> positivity
  have hcost : 0 ≤ cost s p := mul_nonneg hscale ((pow_nonneg ht 3).trans hfac)
  obtain ⟨hg0,hg⟩ := q16 k ht
  have hpow : p.t^4 ≤ (1/16:ℝ) := by
    have h := pow_le_pow_left₀ ht ht2 4
    norm_num at h
    exact h
  have hpow' : (p.t^4)^k ≤ (1/16:ℝ)^k := pow_le_pow_left₀ (by positivity) hpow k
  have hgap : 16 * q12 (2*k+1) p.t - angle p.t ≤
      error k * shapeFactor s p.t (angle p.t) := calc
    _ ≤ 16 * p.t^(4*k+3) := hg
    _ = 16 * (p.t^4)^k * p.t^3 := by rw [pow_add, pow_mul]; ring
    _ ≤ error k * shapeFactor s p.t (angle p.t) := by
      unfold error
      gcongr
  rw [q25]
  refine ⟨hcost, le_add_of_nonneg_right (mul_nonneg hscale hg0), ?_⟩
  calc
    _ ≤ cost s p + scale s p * (error k * shapeFactor s p.t (angle p.t)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hgap hscale) _
    _ = _ := by unfold cost; ring

private def q27 (u x : Point) : ℝ := u.1*x.1 + u.2*x.2

private lemma q28 {u : Point} (hu : u.1^2+u.2^2=1) :
    |u.1| ≤ 1 ∧ |u.2| ≤ 1 := by
  constructor <;> apply abs_le_of_sq_le_sq _ zero_le_one <;>
    nlinarith only [hu, sq_nonneg u.1, sq_nonneg u.2]

-- The two sides of a nondegenerate triangle cannot both project to zero along a unit axis.
private lemma q29 (S : Finset Point) (hn : noncollinear S) :
    ∃ a ∈ S, ∃ d > 0, ∀ (u : Point) (w : ℝ), u.1^2+u.2^2=1 →
      (∀ x∈S, |q27 u x - q27 u a| ≤ w) → d ≤ w := by
  obtain ⟨a,ha,b,hb,c,hc,hdet⟩ := hn
  let U : Set Point := {u | u.1^2+u.2^2=1}
  have hU : IsCompact U := by
    refine (isCompact_closedBall (0:Point) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro u hu
    obtain ⟨h1,h2⟩ := q28 hu
    simpa [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using
      max_le h1 h2
  let f := fun u : Point => max |q27 u b - q27 u a| |q27 u c - q27 u a|
  have hf : Continuous f := by unfold f q27; fun_prop
  obtain ⟨u,hu,hm⟩ := hU.exists_isMinOn ⟨(1,0), by norm_num [U]⟩ hf.continuousOn
  have hp : 0 < f u := by
    by_contra! h
    change max |q27 u b - q27 u a| |q27 u c - q27 u a| ≤ 0 at h
    obtain ⟨h1,h2⟩ := max_le_iff.mp h
    have e1 : q27 u b - q27 u a = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have e2 : q27 u c - q27 u a = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    have z1 : u.1 * detAt a b c =
        (q27 u b - q27 u a)*(c.2-a.2) - (q27 u c-q27 u a)*(b.2-a.2) := by
      unfold q27 detAt
      ring
    have z2 : u.2 * detAt a b c =
        (b.1-a.1)*(q27 u c-q27 u a) - (c.1-a.1)*(q27 u b-q27 u a) := by
      unfold q27 detAt
      ring
    rw [e1,e2] at z1 z2
    have eu1 : u.1 = 0 := (mul_eq_zero.mp (by simpa using z1)).resolve_right hdet
    have eu2 : u.2 = 0 := (mul_eq_zero.mp (by simpa using z2)).resolve_right hdet
    norm_num [U, eu1, eu2] at hu
  refine ⟨a,ha,f u,hp,fun v w hv hw => (hm hv).trans ?_⟩
  exact max_le (hw b hb) (hw c hc)

private lemma q30 (p : Pose) (x : Point) (hu : p.axis.1^2+p.axis.2^2=1) :
    normSq p x = (x.1-p.center.1)^2+(x.2-p.center.2)^2 := by
  unfold normSq axial transverse
  calc
    _ = (p.axis.1^2+p.axis.2^2)*((x.1-p.center.1)^2+(x.2-p.center.2)^2) := by ring
    _ = _ := by rw [hu, one_mul]

private lemma q31 {s : ShapeCost} {p : Pose} {x : Point}
    (hr : 0 ≤ p.radius) (hx : contains s p x) : |axial p x| ≤ p.radius := by
  apply abs_le_of_sq_le_sq _ hr
  have h := hx.1
  unfold normSq at h
  linarith [sq_nonneg (transverse p x)]

private lemma q32 {s : ShapeCost} {p : Pose} {x : Point}
    (hs : isSegment s = false) (hp : regularPose p) (hx : contains s p x) :
    |transverse p x| ≤ 8*p.radius*p.t := by
  obtain ⟨hr,_,ht,hd⟩ := hp
  let a := angle p.t/2
  have ha : 0 ≤ a := by dsimp [a]; linarith [(q5 ht hd).1]
  have hb : a ≤ 8*p.t := by dsimp [a]; linarith [(q24 ht hd).2.1]
  have hD : 0 ≤ normSq p x := by unfold normSq; positivity
  have hsq := Real.sq_sqrt hD
  have hR : √(normSq p x) ≤ p.radius :=
    (sq_le_sq₀ (sqrt_nonneg _) hr).mp (by rw [hsq]; exact hx.1)
  have htD : |transverse p x| ≤ √(normSq p x) := by
    apply abs_le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [hsq]
    unfold normSq
    linarith [sq_nonneg (axial p x)]
  suffices hh : |transverse p x| ≤ p.radius*a by
    grw [hh, hb]
    ring_nf
    rfl
  by_cases h : 1 ≤ a
  · exact (htD.trans hR).trans (le_mul_of_one_le_right hr h)
  · have hc : 0 ≤ cos a := by
      have hh := Real.one_sub_sq_div_two_le_cos (x := a)
      have hsq' : a^2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ ha (le_of_not_ge h) 2
      linarith
    have hz : √(normSq p x)*cos a ≤ axial p x := by
      simpa only [contains, hs, Bool.false_eq_true, if_false] using hx.2
    have hz2 := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hc) hz 2
    rw [mul_pow, hsq] at hz2
    have hsin := Real.sin_sq_add_cos_sq a
    have hh : (transverse p x)^2 ≤ (normSq p x)*sin a^2 := by
      have he := congrArg (fun y : ℝ => normSq p x * y) hsin
      have hh : (normSq p x)*cos a^2 ≤ (axial p x)^2 := hz2
      unfold normSq at he hh ⊢
      nlinarith only [he, hh]
    have hsa : sin a^2 ≤ a^2 := Real.sin_sq_le_sq
    apply abs_le_of_sq_le_sq _ (mul_nonneg hr ha)
    calc
      _ ≤ normSq p x * sin a^2 := hh
      _ ≤ p.radius^2*a^2 := mul_le_mul hx.1 hsa (sq_nonneg _) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm

private lemma q33 {S : Finset Point} {a : Point} (ha : a ∈ S)
    {d : ℝ} (hw : ∀ (u : Point) (w : ℝ), u.1^2+u.2^2=1 →
      (∀ x∈S, |q27 u x - q27 u a| ≤ w) → d ≤ w)
    {s : ShapeCost} {p : Pose} (hf : feasible s S p) :
    if isSegment s then d ≤ 32*p.radius*p.t^2 else d ≤ 16*p.radius*p.t := by
  obtain ⟨hp,hx⟩ := hf
  have hp' := hp
  obtain ⟨hr,hu,ht,hd⟩ := hp
  by_cases hs : isSegment s = true
  · simp only [hs, if_true]
    have hh : p.radius*(1-cos (angle p.t/2)) ≤ 32*p.radius*p.t^2 := by
      have hab := (q24 ht hd).2.1
      have hn := (q5 ht hd).1
      have hsq : (angle p.t/2)^2 ≤ (8*p.t)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hc := Real.one_sub_sq_div_two_le_cos (x := angle p.t/2)
      have he := mul_le_mul_of_nonneg_left (show 1-cos (angle p.t/2) ≤ 32*p.t^2 by
        nlinarith only [hsq,hc]) hr
      nlinarith only [he]
    apply (hw p.axis _ hu ?_).trans hh
    intro x hxm
    rw [show q27 p.axis x - q27 p.axis a = axial p x - axial p a by unfold q27 axial; ring]
    have h1 (y : Point) (hy : y ∈ S) :
        p.radius * cos (angle p.t/2) ≤ axial p y ∧ axial p y ≤ p.radius := by
      refine ⟨?_, (abs_le.mp (q31 hr (hx y hy))).2⟩
      simpa only [contains, hs, if_true] using (hx y hy).2
    obtain ⟨hxl,hxu⟩ := h1 x hxm
    obtain ⟨hal,hau⟩ := h1 a ha
    apply abs_le.mpr
    constructor <;> linarith
  · have hs' : isSegment s = false := Bool.eq_false_of_not_eq_true hs
    simp only [hs', Bool.false_eq_true, if_false]
    let u : Point := (-p.axis.2,p.axis.1)
    apply hw u _ (by dsimp [u]; nlinarith only [hu])
    intro x hxm
    rw [show q27 u x - q27 u a = transverse p x - transverse p a by
      unfold u q27 transverse
      ring]
    have h1 := abs_le.mp (q32 hs' hp' (hx x hxm))
    have h2 := abs_le.mp (q32 hs' hp' (hx a ha))
    apply abs_le.mpr
    constructor <;> linarith

-- The q29 bounds control the radius on every cost sublevel, even as the aperture tends to zero.
private lemma q34 (s : ShapeCost) (S : Finset Point) (hn : noncollinear S)
    (B : ℝ) :
    ∃ R : ℝ, ∀ p : Pose, feasible s S p → cost s p ≤ B → p.radius ≤ R := by
  obtain ⟨a,ha,d,hd,hw⟩ := q29 S hn
  have data (p : Pose) (hf : feasible s S p) :
      0 ≤ p.radius ∧ 0 ≤ p.t ∧
      (8*p.t ≤ angle p.t ∧ angle p.t ≤ 16*p.t ∧
        p.t^3 ≤ angle p.t - sin (angle p.t) ∧ 0 ≤ sin (angle p.t/2)) ∧
      (if isSegment s then d ≤ 32*p.radius*p.t^2 else d ≤ 16*p.radius*p.t) :=
    ⟨hf.1.1, hf.1.2.2.1, q24 hf.1.2.2.1 hf.1.2.2.2,
      q33 ha hw hf⟩
  cases s with
  | sectorArea =>
    refine ⟨4*B/d, fun p hf hB => (le_div_iff₀ hd).2 ?_⟩
    obtain ⟨hr,ht,⟨hl,_,_,_⟩,hwidth⟩ := data p hf
    change d ≤ 16*p.radius*p.t at hwidth
    have hc : 4*p.radius^2*p.t ≤ cost .sectorArea p := by
      change 4*p.radius^2*p.t ≤ (p.radius^2/2)*angle p.t
      nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg p.radius)]
    nlinarith only [mul_le_mul_of_nonneg_right hwidth hr, hc, hB]
  | sectorPerimeter =>
    refine ⟨B, fun p hf hB => le_trans ?_ hB⟩
    obtain ⟨hr,ht,⟨hl,_,_,_⟩,_⟩ := data p hf
    change p.radius ≤ p.radius*(2+angle p.t)
    exact le_mul_of_one_le_right hr (by linarith)
  | segmentArea =>
    refine ⟨32^3*(2*B)^2/d^3, fun p hf hB => (le_div_iff₀ (pow_pos hd 3)).2 ?_⟩
    obtain ⟨hr,ht,⟨_,_,hl,_⟩,hwidth⟩ := data p hf
    change d ≤ 32*p.radius*p.t^2 at hwidth
    have hc : p.radius^2*p.t^3 ≤ 2*B := by
      change (p.radius^2/2)*(angle p.t - sin (angle p.t)) ≤ B at hB
      nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg p.radius), hB]
    calc
      p.radius*d^3 ≤ p.radius*(32*p.radius*p.t^2)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hwidth 3) hr
      _ = 32^3*(p.radius^2*p.t^3)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num)
  | segmentPerimeter =>
    refine ⟨32*B^2/d, fun p hf hB => (le_div_iff₀ hd).2 ?_⟩
    obtain ⟨hr,ht,⟨hl,_,_,hs⟩,hwidth⟩ := data p hf
    change d ≤ 32*p.radius*p.t^2 at hwidth
    have hc : p.radius*p.t ≤ B := by
      change p.radius*(angle p.t + 2*sin (angle p.t/2)) ≤ B at hB
      exact (mul_le_mul_of_nonneg_left (by linarith) hr).trans hB
    calc
      p.radius*d ≤ p.radius*(32*p.radius*p.t^2) := mul_le_mul_of_nonneg_left hwidth hr
      _ = 32*(p.radius*p.t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num)

private lemma q35 (s : ShapeCost) (S : Finset Point) :
    ∃ p, p.t = q1 ∧ feasible s S p := by
  let R := ∑ x ∈ S, (|x.1| + |x.2|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  let p : Pose := ⟨(0,0),(1,0),R,q1⟩
  refine ⟨p,rfl,⟨hR,by norm_num [p],q2,q3.le⟩,fun x hx => ?_⟩
  have hle : |x.1| + |x.2| ≤ R :=
    Finset.single_le_sum (f := fun y : Point => |y.1| + |y.2|) (fun y _ => by positivity) hx
  have hsq : x.1^2+x.2^2 ≤ R^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ |x.1|+|x.2| by positivity) hle 2
    nlinarith only [h, sq_abs x.1, sq_abs x.2, mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2)]
  have hs : √(x.1^2+x.2^2) ^ 2 = x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have ha : x.1^2 ≤ x.1^2+x.2^2 := by linarith [sq_nonneg x.2]
  have hc : cos (angle q1/2) = -1 := by rw [q4, show 2*π/2 = π by ring, Real.cos_pi]
  unfold contains
  simp only [p, normSq, axial, transverse, sub_zero, one_mul, zero_mul,
    add_zero, neg_zero, zero_add, hc, mul_neg_one]
  refine ⟨hsq, ?_⟩
  have ha1 : -R ≤ x.1 := (abs_le.mp (abs_le_of_sq_le_sq (ha.trans hsq) hR)).1
  have ha2 : -√(x.1^2+x.2^2) ≤ x.1 :=
    (abs_le.mp (abs_le_of_sq_le_sq (by rw [hs]; exact ha) (sqrt_nonneg _))).1
  split <;> assumption

private abbrev q36 := Point × Point × ℝ × ℝ

private def q37 (v : q36) : Pose := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

private def q38 (p : Pose) : q36 := (p.center,p.axis,p.radius,p.t)

private lemma q39 (p : Pose) : q37 (q38 p) = p := by cases p; rfl

private lemma q40 : Continuous (fun v : q36 => angle (q37 v).t) := by
  change Continuous (fun v : q36 => 16 * arctan v.2.2.2)
  exact continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))

private lemma q41 (x : Point) :
    Continuous (fun v : q36 => normSq (q37 v) x) := by
  unfold normSq axial transverse q37
  dsimp only
  fun_prop

private lemma q42 (s : ShapeCost) (S : Finset Point) :
    IsClosed {v : q36 | feasible s S (q37 v)} := by
  have hc (x : Point) : IsClosed {v : q36 | contains s (q37 v) x} := by
    have hN := q41 x
    have hAx : Continuous (fun v : q36 => axial (q37 v) x) := by
      unfold axial q37
      dsimp only
      fun_prop
    have hR : Continuous (fun v : q36 => (q37 v).radius) := by
      change Continuous (fun v : q36 => v.2.2.1)
      fun_prop
    have hA := q40
    apply IsClosed.inter (isClosed_le hN (hR.pow 2))
    cases s <;> simp only [isSegment, Bool.false_eq_true, if_true, if_false] <;>
      exact isClosed_le (by fun_prop) hAx
  have hReg : IsClosed {v : q36 | regularPose (q37 v)} := by
    change IsClosed ({v : q36 | 0 ≤ v.2.2.1} ∩
      ({v : q36 | v.2.1.1^2+v.2.1.2^2=1} ∩
      ({v : q36 | 0 ≤ v.2.2.2} ∩
      {v : q36 | v.2.2.2^2+2*v.2.2.2≤1})))
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)))
  have he : {v : q36 | feasible s S (q37 v)} =
      {v : q36 | regularPose (q37 v)} ∩
        ⋂ x ∈ S, {v : q36 | contains s (q37 v) x} := by
    ext v
    simp [feasible]
  rw [he]
  exact hReg.inter (isClosed_iInter fun x => isClosed_iInter fun _ => hc x)

private lemma q43 (s : ShapeCost) :
    Continuous (fun v : q36 => cost s (q37 v)) := by
  have hA := q40
  have hR : Continuous (fun v : q36 => (q37 v).radius) := by
    change Continuous (fun v : q36 => v.2.2.1)
    fun_prop
  cases s <;> simp only [cost, shapeFactor, scale, isArea,
    Bool.false_eq_true, if_true, if_false] <;> fun_prop

private lemma q44 (k : ℕ) (s : ShapeCost) :
    Continuous (fun v : q36 => polyValue k s (q37 v)) := by
  have hA := q40
  have hC := q43 s
  have hDiff : Differentiable ℝ (q12 (2*k+1)) :=
    fun x => (q14 (2*k+1) x).differentiableAt
  have hP := hDiff.continuous
  have hT : Continuous (fun v : q36 => (q37 v).t) := by
    change Continuous (fun v : q36 => v.2.2.2)
    fun_prop
  have hR : Continuous (fun v : q36 => (q37 v).radius) := by
    change Continuous (fun v : q36 => v.2.2.1)
    fun_prop
  rw [show (fun v : q36 => polyValue k s (q37 v)) =
    fun v => cost s (q37 v) + scale s (q37 v) *
      (16 * q12 (2*k+1) (q37 v).t - angle (q37 v).t) by
        funext v; exact q25 k s (q37 v)]
  have hScale : Continuous (fun v : q36 => scale s (q37 v)) := by
    cases s <;> simp only [scale, isArea, Bool.false_eq_true, if_true, if_false] <;> fun_prop
  exact hC.add (hScale.mul ((continuous_const.mul (hP.comp hT)).sub hA))

private lemma q45 {p : Pose} {x : Point} {s : ShapeCost}
    (hp : regularPose p) (hx : contains s p x) :
    p.center ∈ Metric.closedBall x p.radius := by
  have h := hx.1
  rw [q30 p x hp.2.1] at h
  have h1 : |p.center.1-x.1| ≤ p.radius := by
    apply abs_le_of_sq_le_sq _ hp.1
    nlinarith only [h, sq_nonneg (x.2-p.center.2)]
  have h2 : |p.center.2-x.2| ≤ p.radius := by
    apply abs_le_of_sq_le_sq _ hp.1
    nlinarith only [h, sq_nonneg (x.1-p.center.1)]
  simpa [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using max_le h1 h2

-- The cost sublevel through a q1 disk is a nonempty compact set of poses.
private lemma q46 (s : ShapeCost) (S : Finset Point) (hn : noncollinear S)
    (F : Pose → ℝ) (hF : Continuous (fun v : q36 => F (q37 v)))
    (hle : ∀ p, regularPose p → cost s p ≤ F p)
    (T : Set ℝ) (hT : IsClosed T) (hfull : q1 ∈ T) :
    ∃ p, feasible s S p ∧ p.t ∈ T ∧
      ∀ q, feasible s S q → q.t ∈ T → F p ≤ F q := by
  obtain ⟨p₀, hp₀t, hp₀⟩ := q35 s S
  have hne := hn
  obtain ⟨x, hx, _⟩ := hne
  let B := F p₀
  obtain ⟨R, hR⟩ := q34 s S hn B
  let X : Set q36 := {v | feasible s S (q37 v) ∧ (q37 v).t ∈ T ∧ F (q37 v) ≤ B}
  have ht : Continuous (fun v : q36 => (q37 v).t) := by
    change Continuous (fun v : q36 => v.2.2.2)
    fun_prop
  have hXclosed : IsClosed X :=
    (q42 s S).inter ((hT.preimage ht).inter (isClosed_le hF continuous_const))
  have hXcompact : IsCompact X := by
    have hrad := isCompact_Icc (a := (0:ℝ)) (b := R)
    have hparam := isCompact_Icc (a := (0:ℝ)) (b := 1/2)
    have hbox := (isCompact_closedBall x R).prod
      ((isCompact_closedBall (0:Point) 1).prod (hrad.prod hparam))
    refine hbox.of_isClosed_subset hXclosed ?_
    intro v hv
    let p := q37 v
    have hp : feasible s S p := hv.1
    obtain ⟨hr,hu,ht0,ht1⟩ := hp.1
    have hbr : p.radius ≤ R := hR p hp ((hle p hp.1).trans hv.2.2)
    have hbc : p.center ∈ Metric.closedBall x R :=
      Metric.closedBall_subset_closedBall hbr (q45 hp.1 (hp.2 x hx))
    have hbu : p.axis ∈ Metric.closedBall (0:Point) 1 := by
      obtain ⟨h1,h2⟩ := q28 hu
      simpa [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using
        max_le h1 h2
    exact ⟨hbc,hbu,⟨hr,hbr⟩,⟨ht0,q0 ht0 ht1⟩⟩
  have hp₀X : q38 p₀ ∈ X := by
    change feasible s S (q37 (q38 p₀)) ∧ (q37 (q38 p₀)).t ∈ T ∧
      F (q37 (q38 p₀)) ≤ B
    rw [q39]
    exact ⟨hp₀,by simpa only [hp₀t] using hfull,le_rfl⟩
  obtain ⟨v,hv,hm⟩ := hXcompact.exists_isMinOn ⟨q38 p₀,hp₀X⟩ hF.continuousOn
  refine ⟨q37 v,hv.1,hv.2.1,fun q hq hqt => ?_⟩
  by_cases hb : F q ≤ B
  · have hqX : q38 q ∈ X := by
      change feasible s S (q37 (q38 q)) ∧ (q37 (q38 q)).t ∈ T ∧
        F (q37 (q38 q)) ≤ B
      rw [q39]
      exact ⟨hq,hqt,hb⟩
    have hqmin : F (q37 v) ≤ F (q37 (q38 q)) := hm hqX
    simpa only [q39] using hqmin
  · exact hv.2.2.trans (le_of_not_ge hb)

private lemma q47 (s : ShapeCost) (S : Finset Point) (hn : noncollinear S)
    (F : ShapeCost → Pose → ℝ)
    (hF : ∀ a, Continuous (fun v : q36 => F a (q37 v)))
    (hle : ∀ a p, regularPose p → cost a p ≤ F a p) :
    ∃ a p, (allowed s a p ∧ feasible a S p) ∧
      ∀ a' q, allowed s a' q → feasible a' S q → F a p ≤ F a' q := by
  obtain ⟨p,hp,_,hm⟩ := q46 s S hn (F s) (hF s) (hle s) univ isClosed_univ trivial
  by_cases h : s = .sectorPerimeter
  · subst s
    let T : Set ℝ := {t | t^2+2*t=1}
    have hT : IsClosed T := isClosed_eq (by fun_prop) continuous_const
    obtain ⟨p',hp',hp'T,hm'⟩ :=
      q46 .segmentPerimeter S hn (F .segmentPerimeter) (hF _) (hle _) T hT q3
    by_cases hc : F .sectorPerimeter p ≤ F .segmentPerimeter p'
    · refine ⟨.sectorPerimeter,p,⟨Or.inl rfl,hp⟩,fun a q ha hq => ?_⟩
      rcases ha with rfl | ⟨_,rfl,hqt⟩
      · exact hm q hq trivial
      · exact hc.trans (hm' q hq hqt)
    · refine ⟨.segmentPerimeter,p',⟨Or.inr ⟨rfl,rfl,hp'T⟩,hp'⟩,fun a q ha hq => ?_⟩
      rcases ha with rfl | ⟨_,rfl,hqt⟩
      · exact (le_of_not_ge hc).trans (hm q hq trivial)
      · exact hm' q hq hqt
  · refine ⟨s,p,⟨Or.inl rfl,hp⟩,fun a q ha hq => ?_⟩
    rcases ha with rfl | ⟨h',_,_⟩
    · exact hm q hq trivial
    · exact (h h').elim

private lemma q48 (bits : ℕ) :
    (1+error (bits+2))^2 ≤ 1+(1/2:ℝ)^bits := by
  let u := (1/16:ℝ)^bits
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hle : u ≤ (1/2:ℝ)^bits := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he : error (bits+2) = u/16 := by
    unfold error u
    rw [pow_add]
    norm_num
    ring
  rw [he]
  nlinarith only [hu, hle, mul_le_mul_of_nonneg_left hu1 hu]

theorem OMA.solution : type_of% @OMA.S_mo_361590.main := by
  have hm (k : ℕ) (s : ShapeCost) (S : Finset Point) (hn : noncollinear S) :
      ∃ a p, polyFeasible s a S p ∧ ∀ a' q, polyFeasible s a' S q →
        polyValue k a p ≤ polyValue k a' q := by
    obtain ⟨a,p,hp,hmin⟩ := q47 s S hn (polyValue k) (q44 k)
      (fun a p h => (q26 k a p h).2.1)
    exact ⟨a,p,(q11 s a S p).mpr hp,fun a' q hq =>
      hmin a' q ((q11 s a' S q).mp hq).1 ((q11 s a' S q).mp hq).2⟩
  refine ⟨q22,q21,fun s S hn =>
    q47 s S hn cost q43 (fun _ _ _ => le_rfl),hm,?_,q18⟩
  intro s S hn bits
  let k := bits+2
  have he : 0 ≤ error k := by unfold error; positivity
  obtain ⟨a,p,hp,hmin⟩ := hm k s S hn
  constructor
  · refine ⟨a,p,hp,fun b q hq => (hmin b q hq).trans ?_⟩
    have h := (q11 s b S q).mp hq
    obtain ⟨h0,h1,_⟩ := q26 k b q h.2.1
    exact le_mul_of_one_le_left (h0.trans h1) (by linarith)
  · intro b q hq
    obtain ⟨ha,hf⟩ := (q11 s b S q).mp hq.1
    refine ⟨ha,hf,fun b' q' ha' hf' => ?_⟩
    have hq' := (q11 s b' S q').mpr ⟨ha',hf'⟩
    obtain ⟨h0,_,h2⟩ := q26 k b' q' hf'.1
    have h1 := (q26 k b q hf.1).2.1
    calc
      cost b q ≤ polyValue k b q := h1
      _ ≤ (1+error k)*polyValue k b' q' := hq.2 b' q' hq'
      _ ≤ (1+error k)*((1+error k)*cost b' q') :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (1+error k)^2*cost b' q' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (q48 bits) h0
