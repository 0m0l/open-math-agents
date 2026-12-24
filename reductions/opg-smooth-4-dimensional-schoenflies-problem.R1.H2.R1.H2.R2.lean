import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1

/-!
Compactify the ordered pairs of distinct sphere points by remembering their
normalized difference. The new points on the diagonal retain directions.
Use the maximum norm so that a scalar approximation theorem suffices.

A continuous nonzero field on the compact space of chords times the time
interval has a positive minimum norm. Discretize time at a single scale,
then approximate each interior slice independently. Both ends of every
resulting edge stay in a common ball missing zero at each chord. Convexity
therefore gives a lower bound for the entire edge, with one integer
constant for the whole chain.
-/

open Set Metric

namespace OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2

/-- Deform a regular polynomial sphere from a round parametrization through
maps whose normalized differences extend jointly and never vanish, including
at limiting tangent directions. The intermediate maps are unrestricted. -/
def H1 : Prop :=
  let V := Fin 4 → ℝ
  let S := {x : V | ∑ i, x i ^ 2 = 1}
  let z := fun x y : V => (x, y, ‖x - y‖⁻¹ • (x - y))
  let K := closure {w | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w = z x y}
  let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let ev := fun (P : Poly) (x : V) (i : Fin 4) => MvPolynomial.aeval x (P i)
  ∀ P : Poly, (∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ S, ∀ y ∈ S,
      ∑ i, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i, (ev P x i - ev P y i) ^ 2) →
    ∃ (Q : Poly) (f : ℝ → V → V) (D : ℝ × (V × V × V) → V),
      ev Q '' S = S ∧ f 0 = ev Q ∧ f 1 = ev P ∧
      ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ K, D w ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        D (s, z x y) = ‖x - y‖⁻¹ • (f s x - f s y)

/-- Scalar approximation on the sphere in the seminorm of divided differences.
There is no injectivity, deformation, or lower bound assumption here. -/
def H2 : Prop :=
  let V := Fin 4 → ℝ
  let S := {x : V | ∑ i, x i ^ 2 = 1}
  let z := fun x y : V => (x, y, ‖x - y‖⁻¹ • (x - y))
  let K := closure {w | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w = z x y}
  ∀ g : V → ℝ, (∃ d : V × V × V → ℝ, ContinuousOn d K ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d (z x y) = ‖x - y‖⁻¹ * (g x - g y)) →
    ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial (Fin 4) ℚ,
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      |‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) -
        ‖x - y‖⁻¹ * (g x - g y)| ≤ ε

lemma mesh {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (s : Fin (m+1) → ℝ), s 0 = 0 ∧ s (Fin.last m) = 1 ∧
      (∀ j, s j ∈ Icc (0 : ℝ) 1) ∧ ∀ k : Fin m, dist (s k.castSucc) (s k.succ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n+1, fun j => (j.val : ℝ) / (n + 1), by simp, ?_, ?_, ?_⟩
  · simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  · intro j
    have hj : j.val ≤ n + 1 := by omega
    exact ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      (by exact_mod_cast hj)⟩
  · intro k
    rw [Real.dist_eq, ← sub_div]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show (k.val : ℝ) - (k.val + 1) = -1 by ring, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    exact hn

noncomputable section

private abbrev V := Fin 4 → ℝ
private abbrev W := V × V × V
private abbrev Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
private def S := {x : V | ∑ i, x i ^ 2 = 1}
private def z (x y : V) : W := (x, y, ‖x - y‖⁻¹ • (x - y))
private def K := closure {w | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w = z x y}
private def ev (P : Poly) (x : V) (i : Fin 4) : ℝ := MvPolynomial.aeval x (P i)
private def chord (f : V → V) (x y : V) := ‖x - y‖⁻¹ • (f x - f y)

private lemma sq_lower (x : V) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (by positivity) (by positivity), sq_abs]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mp h

private lemma sq_upper (x : V) : ∑ i, x i ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin 4, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at hi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = _ := by simp

private lemma compact_chords : IsCompact K := by
  have hs (x : V) (hx : x ∈ S) : ‖x‖ ≤ 1 := by
    have h := sq_lower x
    rw [show ∑ i, x i ^ 2 = 1 from hx] at h
    nlinarith
  refine (isCompact_closedBall (0 : W) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [mem_closedBall, dist_zero_right, z, Prod.norm_def, Prod.norm_def]
  refine max_le (hs x hx) (max_le (hs y hy) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]

private lemma approximate (h : H2) (g : V → V) (d : W → V) (hd : ContinuousOn d K)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d (z x y) = chord g x y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Poly, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist (chord (ev A) x y) (d (z x y)) ≤ ε := by
  have cert (i : Fin 4) : ∃ u : W → ℝ, ContinuousOn u K ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → u (z x y) = ‖x - y‖⁻¹ * (g x i - g y i) := by
    refine ⟨fun w => d w i, (continuous_apply i).comp_continuousOn hd, ?_⟩
    intro x hx y hy hxy
    dsimp only
    rw [he x hx y hy hxy]
    rfl
  choose A hA using fun i : Fin 4 => h (fun x => g x i) (cert i) ε hε
  refine ⟨A, fun x hx y hy hxy => ?_⟩
  rw [he x hx y hy hxy, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hε.le).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact hA i x hx y hy hxy

private lemma edge {a : ℝ} {N : ℕ} (hN : 4 ≤ (N : ℝ) * a)
    (A B : Poly) (x y : V) (v : V) (hv : a ≤ ‖v‖)
    (hA : dist (chord (ev A) x y) v ≤ a / 2)
    (hB : dist (chord (ev B) x y) v ≤ a / 2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 *
      ∑ i, ((1 - t) * ev A x i + t * ev B x i -
        ((1 - t) * ev A y i + t * ev B y i)) ^ 2 := by
  let u : V := (1 - t) • (ev A x - ev A y) + t • (ev B x - ev B y)
  have hc : ‖x - y‖⁻¹ • u ∈ closedBall v (a / 2) := by
    dsimp only [u]
    rw [smul_add, smul_comm ‖x - y‖⁻¹ (1 - t), smul_comm ‖x - y‖⁻¹ t]
    exact convex_closedBall v (a / 2) (mem_closedBall.mpr hA) (mem_closedBall.mpr hB)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hc
  have hb : a / 2 ≤ ‖‖x - y‖⁻¹ • u‖ := by
    linarith [norm_sub_norm_le v (‖x - y‖⁻¹ • u)]
  have hu : a / 2 * ‖x - y‖ ≤ ‖u‖ := by
    by_cases hn : ‖x - y‖ = 0
    · simp [hn]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul] at hb
    exact (le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).mp hb
  have hnu : 2 * ‖x - y‖ ≤ (N : ℝ) * ‖u‖ := by
    nlinarith only [mul_le_mul_of_nonneg_right hN (norm_nonneg (x - y)),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) N)]
  calc
    _ ≤ 4 * ‖x - y‖ ^ 2 := sq_upper (x - y)
    _ ≤ (N : ℝ) ^ 2 * ‖u‖ ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hnu 2]
    _ ≤ (N : ℝ) ^ 2 * ∑ i, u i ^ 2 := by gcongr; exact sq_lower u
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [u, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

private lemma sample (h : H2) (P Q : Poly) (f : ℝ → V → V) (D : ℝ × W → V)
    (hf0 : f 0 = ev Q) (hf1 : f 1 = ev P)
    (hc : ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ K))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      D (s, z x y) = chord (f s) x y)
    (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ A : Poly, (s = 0 → A = Q) ∧ (s = 1 → A = P) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist (chord (ev A) x y) (D (s, z x y)) ≤ ε := by
  by_cases h0 : s = 0
  · subst s
    refine ⟨Q, fun _ => rfl, by simp, fun x hx y hy hxy => ?_⟩
    rw [he 0 hs x hx y hy hxy, hf0, dist_self]
    exact hε.le
  by_cases h1 : s = 1
  · subst s
    refine ⟨P, by simp, fun _ => rfl, fun x hx y hy hxy => ?_⟩
    rw [he 1 hs x hx y hy hxy, hf1, dist_self]
    exact hε.le
  have hd : ContinuousOn (fun w : W => D (s, w)) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hs, hw⟩)
  obtain ⟨A, hA⟩ := approximate h (f s) _ hd (he s hs) ε hε
  exact ⟨A, fun e => (h0 e).elim, fun e => (h1 e).elim, hA⟩

theorem main : H1 → H2 →
    OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H2 := by
  intro h₁ h₂
  dsimp only [OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H2]
  intro P hP
  obtain ⟨Q, f, D, hQ, hf0, hf1, hc, hn, he⟩ :=
    h₁ P (by
      obtain ⟨N, hN, h⟩ := hP
      exact ⟨N, hN, fun x hx y hy => h x y hx hy⟩)
  change ev Q '' S = S at hQ
  change ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ K) at hc
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod compact_chords
  obtain ⟨a, ha, hv⟩ := hk.exists_forall_le' hc.norm (a := 0)
    (fun w hw => norm_pos_iff.mpr (hn w hw))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) (a / 4) (by positivity)
  obtain ⟨m, s, hs0, hs1, hs, hstep⟩ := mesh hδ
  choose C h0 h1 herr using fun j => sample h₂ P Q f D hf0 hf1 hc he
    (a / 4) (by positivity) (s j) (hs j)
  refine ⟨m, C, h1 _ hs1, ?_, ?_, ?_⟩
  · rw [h0 _ hs0]
    intro x hx
    exact (show ev Q x ∈ S from hQ.le ⟨x, hx, rfl⟩)
  · rw [h0 _ hs0]
    intro y hy
    obtain ⟨x, hx, heq⟩ := (show y ∈ ev Q '' S by rw [hQ]; exact hy)
    exact ⟨x, hx, congrFun heq⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (4 / a)
    intro k
    refine ⟨N, fun t ht x y hx hy => ?_⟩
    by_cases hxy : x = y
    · subst y
      simp
    have hz : z x y ∈ K := subset_closure ⟨x, hx, y, hy, hxy, rfl⟩
    have hnear := hu (s k.castSucc, z x y) ⟨hs _, hz⟩ (s k.succ, z x y) ⟨hs _, hz⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hstep k)
    refine edge ((div_lt_iff₀ ha).mp hN).le (C k.castSucc) (C k.succ) x y _
      (hv (s k.castSucc, z x y) ⟨hs _, hz⟩) ?_ ?_ t ht
    · exact (herr k.castSucc x hx y hy hxy).trans (by linarith)
    · exact (dist_triangle_right _ _ (D (s k.succ, z x y))).trans
        ((add_le_add (herr k.succ x hx y hy hxy) hnear.le).trans (by linarith))

end

end OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2
