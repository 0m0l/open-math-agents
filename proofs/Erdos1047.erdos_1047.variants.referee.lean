import FormalConjectures.ErdosProblems.«1047»

section
open Set Metric Polynomial

theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.referee := by
  let p : ℂ[X] := X * (X ^ 5 - 1)
  have ep (z : ℂ) : p.eval z = z * (z ^ 5 - 1) := by simp [p]
  have np (z : ℂ) : ‖p.eval z‖ = ‖z‖ * ‖z ^ 5 - 1‖ := by rw [ep, norm_mul]
  let R : ℝ := (6 : ℝ) ^ (-(1 : ℝ) / 5)
  have hRp : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR5 : R ^ 5 = 1 / 6 := by dsimp [R]; rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (6 : ℝ))]; norm_num [Real.rpow_neg_one]
  have hR1 : R < 1 := by by_contra! h; have := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) h 5; norm_num [hR5] at this
  have hth : 5 * (6 : ℝ) ^ (-(6 : ℝ) / 5) = 5 * R / 6 := by
    rw [show -(6 : ℝ) / 5 = -(1 : ℝ) / 5 + (-1) by norm_num, Real.rpow_add (by norm_num : 0 < (6 : ℝ)), Real.rpow_neg_one]; dsimp [R]; ring
  rw [hth]
  let S : Set ℂ := {z | ‖p.eval z‖ < 5 * R / 6}
  change (Erdos1047.componentsIn S).ncard = 6 ∧ ∃ t ∈ Erdos1047.componentsIn S, ¬ Convex ℝ t
  have hSo : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have hav {z : ℂ} (hz : z ∈ S) : ‖z‖ ≠ R := fun he => by
    have h := norm_sub_norm_le (1 : ℂ) (z ^ 5); rw [norm_sub_rev] at h; simp only [norm_one, norm_pow, he, hR5] at h
    change ‖p.eval z‖ < 5 * R / 6 at hz; rw [np, he] at hz; linarith [mul_le_mul_of_nonneg_left h hRp.le]
  have hom : IsOpenMap p.eval := by
    obtain ⟨c, hc⟩ | ho := (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap
    · have h := (hc 0).trans (hc 2).symm; norm_num [ep] at h
    · exact ho
  have hss {z w : ℂ} (hw : w ∈ connectedComponentIn S z) : ‖w‖ < R ↔ ‖z‖ < R := by
    have hz : z ∈ connectedComponentIn S z := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
    have st {a b : ℂ} (ha : a ∈ connectedComponentIn S z) (hb : b ∈ connectedComponentIn S z) (hl : ‖a‖ < R) : ‖b‖ < R :=
      isPreconnected_connectedComponentIn.gt_of_ne continuous_norm.continuousOn (fun _ h => hav (connectedComponentIn_subset _ _ h)) ⟨a, ha, hl⟩ hb
    exact ⟨st hw hz, st hz hw⟩
  let F : Set ℂ := {z | z ^ 5 = 1}
  have hFeq : F = (nthRootsFinset 5 (1 : ℂ) : Set ℂ) := by ext z; exact (mem_nthRootsFinset (by decide) (1 : ℂ)).symm
  have hFfin : F.Finite := hFeq ▸ Finset.finite_toSet _
  have nF {z : ℂ} (hz : z ^ 5 = 1) : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)
  have hrt {z : ℂ} (hz : z ∈ insert 0 F) : z ∈ S := by
    have h : p.eval z = 0 := by
      rcases mem_insert_iff.1 hz with rfl | hz
      · simp [ep]
      · change z ^ 5 = 1 at hz; simp [ep, hz]
    change ‖p.eval z‖ < 5 * R / 6; rw [h, norm_zero]; linarith
  have hcard : (Erdos1047.componentsIn S).ncard = 6 := by
    have himg : Erdos1047.componentsIn S = connectedComponentIn S '' insert 0 F := by
      ext T; refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨w, hw, e⟩ => ⟨w, hrt hw, e.symm⟩⟩
      subst e; let T := connectedComponentIn S z; let D := ball (0 : ℂ) (5 * R / 6)
      have hD (w : ℂ) : p.eval w ∈ D ↔ w ∈ S := by change dist (p.eval w) 0 < _ ↔ ‖p.eval w‖ < _; rw [dist_zero_right]
      have hpre : IsPreconnected (closure T ∩ S) := isPreconnected_connectedComponentIn.subset_closure (fun _ ht => ⟨subset_closure ht, connectedComponentIn_subset _ _ ht⟩) inter_subset_left
      have hsurj : D ⊆ p.eval '' T := (convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset (hom T hSo.connectedComponentIn)
        ⟨p.eval z, (hD z).2 hz, ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
        (by rw [p.isClosedMap_eval.closure_image_eq_of_continuous p.continuous]; rintro _ ⟨⟨w, hw, rfl⟩, hwD⟩
            exact ⟨w, hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right ⟨hw, (hD w).1 hwD⟩, rfl⟩)
      obtain ⟨w, hw, hp⟩ := hsurj (mem_ball_self (by linarith))
      dsimp only at hp; rw [ep, mul_eq_zero, sub_eq_zero] at hp
      exact ⟨w, mem_insert_iff.2 hp, (connectedComponentIn_eq hw).symm⟩
    have hinj : InjOn (connectedComponentIn S) (insert 0 F) := fun z hz w hw he => by
      have hwT : w ∈ connectedComponentIn S z := he ▸ mem_connectedComponentIn (hrt hw)
      have hs := hss hwT
      rcases mem_insert_iff.1 hz with rfl | hz
      · rcases mem_insert_iff.1 hw with rfl | hw
        · rfl
        · have h := hs.2 (by simpa using hRp); rw [nF hw] at h; linarith
      · rcases mem_insert_iff.1 hw with rfl | hw
        · have h := hs.1 (by simpa using hRp); rw [nF hz] at h; linarith
        · let T := connectedComponentIn S z; have hzT : z ∈ T := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hwT⟩)
          let fr (v : ℂ) : ℂ := v ^ ((5 : ℂ)⁻¹); let dir (v : ℂ) : ℂ := v / fr (v ^ 5)
          have hslit (v : ℂ) (hv : v ∈ T) : v ^ 5 ∈ Complex.slitPlane := by
            have hvS := connectedComponentIn_subset S z hv
            have hv' : R < ‖v‖ := lt_of_le_of_ne (le_of_not_gt fun h => by have := (hss hv).1 h; rw [nF hz] at this; linarith) (hav hvS).symm
            have hd : ‖v ^ 5 - 1‖ < (5 : ℝ) / 6 := by change ‖p.eval v‖ < _ at hvS; rw [np] at hvS; by_contra! h; linarith [mul_le_mul hv'.le h (by norm_num : 0 ≤ (5 : ℝ) / 6) (norm_nonneg v)]
            simpa only [show 1 + (v ^ 5 - 1) = v ^ 5 by ring] using Complex.mem_slitPlane_of_norm_lt_one (hd.trans (by norm_num))
          have hne (v : ℂ) (hv : v ∈ T) : fr (v ^ 5) ≠ 0 := fun e => by
            have h : (fr (v ^ 5)) ^ 5 = v ^ 5 := by simp [fr]
            simp only [e, zero_pow (by decide : (5 : ℕ) ≠ 0)] at h; exact Complex.slitPlane_ne_zero (hslit v hv) h.symm
          have hca : ContinuousOn (fun v : ℂ => fr (v ^ 5)) T := fun v hv =>
            ((continuousAt_cpow_const (hslit v hv)).comp' (f := fun x : ℂ => x ^ (5 : ℕ)) (x := v) (by fun_prop)).continuousWithinAt
          have hpre := isPreconnected_connectedComponentIn.image dir (continuous_id.continuousOn.div hca hne)
          have hsub : dir '' T ⊆ F := fun _ ⟨v, hv, e⟩ => e ▸ by change (v / fr (v ^ 5)) ^ 5 = 1; rw [div_pow, show (fr (v ^ 5)) ^ 5 = v ^ 5 by simp [fr]]; exact div_self (Complex.slitPlane_ne_zero (hslit v hv))
          have hs' : (dir '' T).Subsingleton := fun a ha b hb => by_contra fun hab => (hFfin.subset hsub).not_infinite (hpre.infinite_of_nontrivial ⟨a, ha, b, hb, hab⟩)
          change z ^ 5 = 1 at hz; change w ^ 5 = 1 at hw
          simpa [dir, fr, hz, hw] using hs' (mem_image_of_mem dir hzT) (mem_image_of_mem dir hwT)
    rw [himg, hinj.ncard_image, ncard_insert_of_notMem (by simp [F]) hFfin, hFeq, ncard_coe_finset, (Complex.isPrimitiveRoot_exp 5 (by norm_num)).card_nthRootsFinset]
  refine ⟨hcard, connectedComponentIn S 0, ⟨0, hrt (by simp), rfl⟩, fun hconv => ?_⟩
  have hcp {ζ : ℂ} (hζ : ζ ^ 5 = 1) : (R : ℂ) * ζ ∈ closure (connectedComponentIn S 0) := by
    let ray (t : ℝ) : ℂ := (t : ℂ) * ζ; have hc : Continuous ray := Complex.continuous_ofReal.mul_const ζ
    have hsub : ray '' Ico 0 R ⊆ S := fun _ ⟨t, ht, e⟩ => e ▸ by
      have htp : t ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 (ht.2.trans hR1).le 5
      change ‖p.eval ((t : ℂ) * ζ)‖ < 5 * R / 6
      rw [np, norm_mul, nF hζ, mul_one, mul_pow, hζ, mul_one]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.2 htp)]
      have hgap : 0 < (R - t) ^ 2 * (t ^ 4 + 2 * R * t ^ 3 + 3 * R ^ 2 * t ^ 2 + 4 * R ^ 3 * t + 5 * R ^ 4) := by have := sub_pos.2 ht.2; have := ht.1; positivity
      have heq : 5 * R / 6 - (t - t ^ 6) = (R - t) ^ 2 * (t ^ 4 + 2 * R * t ^ 3 + 3 * R ^ 2 * t ^ 2 + 4 * R ^ 3 * t + 5 * R ^ 4) := by linear_combination (6 * t - 5 * R) * hR5
      linarith
    exact closure_mono ((isPreconnected_Ico.image ray hc.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, hRp⟩, by simp [ray]⟩ hsub)
      (mem_closure_image hc.continuousAt (by rw [closure_Ico hRp.ne]; exact right_mem_Icc.2 hRp.le))
  let ζ : ℂ := Complex.exp ((↑(4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)
  have hζ : ζ ^ 5 = 1 := by dsimp [ζ]; rw [← Complex.exp_nat_mul]; convert Complex.exp_nat_mul_two_pi_mul_I 2 using 2; push_cast; ring
  let η : ℂ := (starRingEnd ℂ) ζ
  have hη : η ^ 5 = 1 := by change ((starRingEnd ℂ) ζ) ^ 5 = 1; rw [← map_pow, hζ, map_one]
  let c := Real.cos (Real.pi / 5)
  have hrec : ζ.re = -c := by dsimp [ζ, c]; rw [Complex.exp_ofReal_mul_I_re, show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have hc : (4 : ℝ) / 5 < c := by
    dsimp [c]; rw [Real.cos_pi_div_five]
    have : (11 : ℝ) / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  have hc6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hc.le 6
  have hbd : (5 : ℝ) / 6 < c * ((1 / 6) * c ^ 5 + 1) := by norm_num at hc6; nlinarith only [hc, hc6]
  have hmid := hconv.closure (hcp hζ) (hcp hη) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmn : (1 / 2 : ℝ) • ((R : ℂ) * ζ) + (1 / 2 : ℝ) • ((R : ℂ) * η) = ((-(R * c) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [η, Complex.mul_re, hrec]; ring
    · simp [η, Complex.mul_im]
  rw [hmn] at hmid
  have hmem := closure_minimal ((connectedComponentIn_subset S 0).trans (fun w hw => (show ‖p.eval w‖ < _ from hw).le)) (isClosed_le p.continuous.norm continuous_const) hmid
  change ‖p.eval ((-(R * c) : ℝ) : ℂ)‖ ≤ 5 * R / 6 at hmem
  have hneg : ‖p.eval ((-(R * c) : ℝ) : ℂ)‖ = (R * c) * ((R * c) ^ 5 + 1) := by
    rw [np]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ R * c := mul_nonneg hRp.le (by linarith)
    rw [abs_neg, abs_of_nonneg h0, show (-(R * c)) ^ 5 - 1 = -((R * c) ^ 5 + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [hneg, mul_pow, hR5] at hmem; nlinarith only [mul_lt_mul_of_pos_left hbd hRp, hmem]

end
