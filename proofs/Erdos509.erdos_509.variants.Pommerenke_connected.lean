import FormalConjectures.ErdosProblems.«509»

/-!
Pommerenke's connected lemniscate bound (Pommerenke, Theorem 10, 1961).
Same argument as the incumbent: project onto the direction of `z - c`, place the projected
roots in an interval inside the projected (connected) lemniscate, pull back to the unit circle
by the Joukowski map, and bound the root mean via the Schwarz lemma applied to a logarithm.
Reused from the incumbent (projection argument adapted from the LeanProofs formalization of
Erdős 1046 by Codex and GPT-5.6 Sol): the Schwarz-lemma derivative bound, the pair norm identity,
the maximum-principle bound, the logarithm and its derivative, the endpoint algebra and the
main projection argument. New: unit roots as `exp (arccos t * I)`, endpoint normalisation by
substituting the interval as `[m - h, m + h]`, and many merged steps.
-/

open Complex Metric Polynomial Set
open scoped ComplexConjugate

lemma rd {F : ℂ → ℂ} {d : ℂ} {M : ℝ}
    (hd : HasDerivAt F d 0) (h0 : F 0 = 0)
    (hf : DifferentiableOn ℂ F (ball 0 1))
    (hb : ∀ z ∈ ball 0 1, (F z).re ≤ M) : d.re ≤ 2 * M := by
  suffices ‖d‖ / 2 ≤ M by linarith [le_abs_self d.re, abs_re_le_norm d]
  refine le_of_forall_gt_imp_ge_of_dense fun m hm ↦ ?_
  have hc : 0 < 2 * m := by linarith [show 0 ≤ M by simpa [h0] using hb 0 (by simp)]
  let c : ℂ := ↑(2 * m)
  have hden (z) (hz : z ∈ ball 0 1) : c - F z ≠ 0 := fun he ↦ by
    have := hb z hz
    rw [← sub_eq_zero.mp he] at this
    simp [c] at this
    linarith
  let G (z : ℂ) := F z / (c - F z)
  have hmap : MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    intro z hz
    have h := (hb z hz).trans hm.le
    have hn : ‖F z‖ ≤ ‖c - F z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [Complex.sq_norm, normSq_apply, c]
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h)]
    simpa [h0, mem_closedBall_iff_norm, G, norm_div] using div_le_one_of_le₀ hn (norm_nonneg _)
  have hG : HasDerivAt G (d / c) 0 := by
    simpa [G, h0, div_eq_mul_inv] using hd.fun_mul ((hd.const_sub c).inv (hden 0 (by simp)))
  have hs := norm_deriv_le_one_of_mapsTo_ball (f := G) (hf.div (hf.const_sub c) hden) hmap one_pos
  rw [hG.deriv, norm_div, Complex.norm_of_nonneg hc.le, div_le_one hc] at hs
  linarith

lemma pn {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    ‖(1 - z * v) * (1 - z * conj v)‖ = 2 * |z.re - v.re| := by
  have hz' : z * conj z = 1 := by simpa [hz] using mul_conj' z
  have hv' : v * conj v = 1 := by simpa [hv] using mul_conj' v
  have he : (1 - z * v) * (1 - z * conj v) = z * ((z + conj z) - (v + conj v)) := by
    linear_combination z ^ 2 * hv' - hz'
  rw [he, add_conj, add_conj, ← ofReal_sub, ← mul_sub, norm_mul, hz, one_mul,
    norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma nm {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc (-1) 1)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ∏ i, |h * (z.re - t i)| ≤ 1) :
    Fintype.card ι * Real.log (h / 2) ≤ ∑ i, t i := by
  let ρ (i : ι) := exp (Real.arccos (t i) * I)
  have hρ (i) : ‖ρ i‖ = 1 := norm_exp_ofReal_mul_I _
  have hre (i) : (ρ i).re = t i := by simp [ρ, Real.cos_arccos (ht i).1 (ht i).2]
  let a := Fintype.card ι * Real.log (h / 2)
  have ha : Real.exp a = (h / 2) ^ Fintype.card ι := by
    simp only [a, Real.exp_nat_mul, Real.exp_log (half_pos hh)]
  let P (z : ℂ) := (Real.exp a : ℂ) * ∏ i, (1 - z * ρ i) * (1 - z * conj (ρ i))
  have hP {z : ℂ} (hz : z ∈ ball 0 1) : ‖P z‖ ≤ 1 := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (by dsimp [P]; fun_prop : Differentiable ℂ P).diffContOnCl (fun w hw ↦ ?_) (subset_closure hz)
    have hw' : ‖w‖ = 1 := by simpa using frontier_ball_subset_sphere hw
    dsimp only [P]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_prod, ha]
    simp_rw [pn hw' (hρ _), hre]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc, ← mul_pow]
    simpa [abs_mul, abs_of_pos hh, Finset.prod_mul_distrib] using hb w hw'
  have hs (v : ℂ) (hv : ‖v‖ = 1) (z : ℂ) (hz : z ∈ ball 0 1) : 1 - z * v ∈ slitPlane := by
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by simpa [hv] using hz)
  have hlog (v : ℂ) (hv : ‖v‖ = 1) :
      DifferentiableOn ℂ (fun z ↦ log (1 - z * v)) (ball 0 1) :=
    (show DifferentiableOn ℂ (fun z ↦ 1 - z * v) (ball 0 1) by fun_prop).clog (hs v hv)
  let F (z : ℂ) := ∑ i, (log (1 - z * ρ i) + log (1 - z * conj (ρ i)))
  have hF (z : ℂ) (hz : z ∈ ball 0 1) : (F z).re ≤ -a := by
    have he : exp (F z) = ∏ i, (1 - z * ρ i) * (1 - z * conj (ρ i)) := by
      rw [exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [exp_add, exp_log (slitPlane_ne_zero
        (hs _ (hρ i) z hz)), exp_log (slitPlane_ne_zero (hs _ (by simpa using hρ i) z hz))]
    have hp := hP hz
    dsimp only [P] at hp
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ← he, norm_exp,
      ← Real.exp_add, Real.exp_le_one_iff] at hp
    linarith
  have hD (v : ℂ) : HasDerivAt (fun z : ℂ ↦ log (1 - z * v)) (-v) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const v).const_sub 1).clog (by simp)
  have hDF : HasDerivAt F _ 0 := HasDerivAt.fun_sum fun i _ ↦ (hD _).add (hD _)
  have hd := rd hDF (by simp [F])
    (DifferentiableOn.fun_sum fun i _ ↦ (hlog _ (hρ i)).add (hlog _ (by simpa using hρ i))) hF
  simp only [re_sum, add_re, neg_re, conj_re, hre, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hd
  exact (show a ≤ _ by linarith)

lemma eb {ι : Type*} [Fintype ι] (hn : 0 < Fintype.card ι) {A B : ℝ}
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Icc A B)
    (hb : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1) :
    B - (∑ i, x i) / Fintype.card ι ≤ 2 := by
  have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  rcases le_or_gt B A with hBA | hAB
  · have he i : x i = B := le_antisymm (hx i).2 (hBA.trans (hx i).1)
    simp [he, nsmul_eq_mul, hn'.ne']
  obtain ⟨h, m, hh, rfl, rfl⟩ : ∃ h m, 0 < h ∧ A = m - h ∧ B = m + h :=
    ⟨(B - A) / 2, (A + B) / 2, by linarith, by ring, by ring⟩
  have hj := nm hh (fun i ↦ (x i - m) / h) (fun i ↦ by
    simp only [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
    constructor <;> linarith [(hx i).1, (hx i).2]) fun z hz ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    convert hb (m + h * z.re) ⟨by nlinarith, by nlinarith⟩ using 3 with i
    rw [mul_sub, mul_div_cancel₀ _ hh.ne']
    ring_nf
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, le_div_iff₀ hh] at hj
  rw [sub_le_comm, le_div_iff₀ hn']
  nlinarith [mul_le_mul_of_nonneg_left (show h - 2 ≤ Real.log (h / 2) * h by
    simpa [sub_mul, hh.ne', inv_div] using
      mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (half_pos hh)) hh.le) hn'.le]

theorem OMA.solution : type_of% @Erdos509.erdos_509.variants.Pommerenke_connected := by
  classical
  intro f hf hdeg hE
  let c : ℂ := (∑ j : f.roots, (j : ℂ)) / Fintype.card f.roots
  refine ⟨Unit, fun _ ↦ c, fun _ ↦ 2, fun z hz ↦ mem_iUnion.2 ⟨(), mem_closedBall_iff_norm.2 ?_⟩,
    .of_finite, by simp, fun _ ↦ two_pos⟩
  obtain ⟨u, hu, hdir⟩ := exists_norm_eq_mul_self (z - c)
  let p (w : ℂ) := (u * w).re
  have hp : Continuous p := continuous_re.comp (continuous_const.mul continuous_id)
  let T := insert (p z) (Finset.univ.image fun j : f.roots ↦ p (j : ℂ))
  have hzT : p z ∈ T := Finset.mem_insert_self _ _
  have hT : T.Nonempty := ⟨_, hzT⟩
  let A := T.min' hT
  let B := T.max' hT
  have himage (y) (hy : y ∈ T) : y ∈ p '' {w : ℂ | ‖f.eval w‖ ≤ 1} := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨z, hz, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hr : f.eval (j : ℂ) = 0 := (mem_roots hf.ne_zero).mp Multiset.coe_mem
    exact ⟨j, by simp [hr], rfl⟩
  have hIcc := (hE.image p hp.continuousOn).Icc_subset
    (himage A (T.min'_mem hT)) (himage B (T.max'_mem hT))
  have hx (j : f.roots) : p (j : ℂ) ∈ Icc A B := by
    have hj : p (j : ℂ) ∈ T := by simp [T]
    exact ⟨T.min'_le _ hj, T.le_max' _ hj⟩
  have hs := IsAlgClosed.splits f
  have hprod (y) (hy : y ∈ Icc A B) : ∏ j : f.roots, |y - p (j : ℂ)| ≤ 1 := by
    obtain ⟨w, hw, rfl⟩ := hIcc hy
    calc
      _ ≤ ∏ j : f.roots, ‖w - (j : ℂ)‖ := Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
        fun j _ ↦ by rw [show p w - p j = (u * (w - j)).re by simp [p, mul_sub]]; simpa [hu] using abs_re_le_norm (u * (w - j))
      _ = ‖f.eval w‖ := by
        rw [← norm_prod, hs.eval_eq_prod_roots_of_monic hf]
        exact congrArg (norm ∘ Multiset.prod) (Multiset.map_univ f.roots (w - ·))
      _ ≤ 1 := hw
  have hn : 0 < Fintype.card f.roots := by
    simpa only [Multiset.card_coe, ← hs.natDegree_eq_card_roots] using Nat.pos_of_ne_zero hdeg
  have hmean : p c = (∑ j : f.roots, p (j : ℂ)) / Fintype.card f.roots := by
    simp only [p, c, mul_div_assoc', ← ofReal_natCast, div_ofReal_re, Finset.mul_sum, re_sum]
  rw [show ‖z - c‖ = p z - p c by simpa [p, mul_sub] using congrArg re hdir, hmean]
  linarith [T.le_max' _ hzT, eb hn _ hx hprod]
