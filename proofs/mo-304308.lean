import OMAStatements.S_mo_304308
import Mathlib

private lemma M {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) (h : ∀ x ∈ Set.Ioo a b, 0 ≤ g' x) :
    g a ≤ g b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt) (by simpa using h)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma C {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) (h : ∀ x ∈ Set.Ioo a b, g' x = 0) :
    g a = g b := by
  linarith [M hab hg fun x hx => (h x hx).ge,
    M hab (fun x hx => (hg x hx).fun_neg) fun x hx => neg_nonneg.2 (h x hx).le]

theorem OMA.solution : type_of% @OMA.S_mo_304308.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f R R0 hR0 hf0 hdf0 hR0eq hdf hd2f hdR hReq hfeq
    have hR_exp : ∀ r : ℝ, 0 ≤ r → R r = R0 * Real.exp (f r) := fun r hr => by
      have h := C hr (fun x hx => (hdR x hx.1).hasDerivAt.fun_mul (hdf x hx.1).hasDerivAt.fun_neg.exp)
        fun x hx => by rw [hReq x hx.1.le]; ring
      simp only [hf0, hR0eq, neg_zero, Real.exp_zero, mul_one] at h
      rw [h, mul_assoc, ← Real.exp_add]; simp
    have hR_pos : ∀ r : ℝ, 0 ≤ r → 0 < R r := fun r hr =>
      hR_exp r hr ▸ mul_pos hR0 (Real.exp_pos _)
    have hcons2 : ∀ r : ℝ, 0 ≤ r → R r + deriv f r ^ 2 + f r = R0 := fun r hr => by
      have h := C hr (fun x hx => ((hdR x hx.1).hasDerivAt.fun_add
        ((hd2f x hx.1).hasDerivAt.fun_pow 2)).fun_add (hdf x hx.1).hasDerivAt)
        fun x hx => by rw [hReq x hx.1.le, hfeq x hx.1.le]; ring
      rw [hR0eq, hdf0, hf0] at h; linarith
    have hdf_ub : ∀ r : ℝ, 0 ≤ r → deriv f r ≤ -r / 2 := fun r hr => by
      linarith [M hr (fun x hx => ((hd2f x hx.1).hasDerivAt.fun_add
        ((hasDerivAt_id' x).div_const 2)).fun_neg)
        fun x hx => by linarith [hR_pos x hx.1.le, hfeq x hx.1.le]]
    have hf_ub : ∀ r : ℝ, 0 ≤ r → f r ≤ -r ^ 2 / 4 := fun r hr => by
      linarith [M hr (fun x hx => ((hdf x hx.1).hasDerivAt.fun_add
        ((hasDerivAt_pow 2 x).div_const 4)).fun_neg)
        fun x hx => by norm_num; linarith [hdf_ub x hx.1.le]]
    have hR_ub0 : ∀ r : ℝ, 0 ≤ r → R r ≤ R0 := fun r hr =>
      hR_exp r hr ▸ mul_le_of_le_one_right hR0.le
        (Real.exp_le_one_iff.2 (by linarith [hf_ub r hr, sq_nonneg r]))
    have hdf_lb : ∀ r : ℝ, 0 ≤ r → -(1 + R0) * r / 2 ≤ deriv f r := fun r hr => by
      linarith [M hr (fun x hx => (hd2f x hx.1).hasDerivAt.fun_add
        (((hasDerivAt_id' x).const_mul (1 + R0)).div_const 2))
        fun x hx => by linarith [hR_ub0 x hx.1.le, hfeq x hx.1.le]]
    have hf_lb : ∀ r : ℝ, 0 ≤ r → -(1 + R0) * r ^ 2 / 4 ≤ f r := fun r hr => by
      linarith [M hr (fun x hx => (hdf x hx.1).hasDerivAt.fun_add
        (((hasDerivAt_pow 2 x).const_mul (1 + R0)).div_const 4))
        fun x hx => by norm_num; linarith [hdf_lb x hx.1.le]]
    have hub : ∀ r : ℝ, 0 ≤ r → R r ≤ R0 * Real.exp (-r ^ 2 / 4) := fun r hr =>
      hR_exp r hr ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hf_ub r hr)) hR0.le
    refine ⟨fun r hr => ⟨hR_exp r hr, hR_pos r hr, hcons2 r hr, hf_lb r hr, hf_ub r hr,
      hR_exp r hr ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hf_lb r hr)) hR0.le, hub r hr⟩, ?_⟩
    exact squeeze_zero' (Filter.eventually_atTop.2 ⟨0, fun r hr => (hR_pos r hr).le⟩)
      (Filter.eventually_atTop.2 ⟨0, hub⟩)
      (by simpa [Function.comp_def, neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const four_pos)).const_mul R0)
  · intro psi f R hpsi0 hdpsi0 hdpsi hd2psi hpsi_pos hR_nn hK
    have hdpsi_le : ∀ r : ℝ, 0 ≤ r → deriv psi r ≤ 1 := fun r hr => by
      linarith [M hr (fun x hx => (hd2psi x hx.1).hasDerivAt.fun_neg) fun x hx => by
        linarith [(le_div_iff₀ (hpsi_pos x hx.1)).1 ((hR_nn x hx.1.le).trans (hK x hx.1).ge)]]
    have hpsi_le : ∀ r : ℝ, 0 ≤ r → psi r ≤ r := fun r hr => by
      linarith [M hr (fun x hx => (hasDerivAt_id' x).fun_sub (hdpsi x hx.1).hasDerivAt)
        fun x hx => by linarith [hdpsi_le x hx.1.le]]
    refine ⟨fun r hr => ⟨hdpsi_le r hr, hpsi_le r hr⟩, fun hd2f hfeq r s hr hs =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (f := fun t => deriv f t / psi t) isPreconnected_Ioi
        (fun x hx => ((hd2f x hx).div (hdpsi x (le_of_lt hx)) (hpsi_pos x hx).ne').differentiableWithinAt)
        (fun x hx => ?_) hr hs⟩
    rw [((hd2f x hx).hasDerivAt.fun_div (hdpsi x (le_of_lt hx)).hasDerivAt (hpsi_pos x hx).ne').deriv,
      hfeq x hx, Pi.zero_apply]
    field_simp [(hpsi_pos x hx).ne']; ring
  · intro psi R B hpsi0 hdpsi0 hB0 hB1 hdpsi hd2psi hR_nn hpsi_eq hcont hint_le
    have hle : ∀ a t, 0 ≤ a → a ≤ t → (∀ s ∈ Set.Icc 0 t, 0 ≤ psi s) →
        deriv psi t ≤ deriv psi a := fun a t ha h hn => by
      linarith [M h (fun x hx => (hd2psi x (ha.trans hx.1)).hasDerivAt.fun_neg) fun x hx => by
        have hx0 := ha.trans hx.1.le
        rw [hpsi_eq x hx0]; nlinarith [hR_nn x hx0, hn x ⟨hx0, hx.2.le⟩]]
    have hp : ∀ t, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, 0 ≤ psi s) → psi t ≤ t := fun t ht hn => by
      linarith [M ht (fun x hx => (hasDerivAt_id' x).fun_sub (hdpsi x hx.1).hasDerivAt) fun x hx => by
        linarith [hle 0 x le_rfl hx.1.le fun s hs => hn s ⟨hs.1, hs.2.trans hx.2.le⟩]]
    have hge : ∀ t, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, 0 ≤ psi s) → 1 - B ≤ deriv psi t :=
      fun t ht hn => by
        linarith [hint_le t ht, intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
          (fun x hx => (hd2psi x hx.1).fun_neg.continuousAt.continuousWithinAt)
          (fun x hx => (hd2psi x hx.1.le).hasDerivAt.fun_neg.hasDerivWithinAt)
          (hcont t ht).integrableOn_Icc fun x hx => by
            rw [hpsi_eq x hx.1.le]
            nlinarith [hR_nn x hx.1.le, hp x hx.1.le fun s hs => hn s ⟨hs.1, hs.2.trans hx.2.le⟩]]
    have hpos : ∀ s, 0 ≤ s → (∀ x ∈ Set.Ioo 0 s, 0 ≤ deriv psi x) → 0 ≤ psi s :=
      fun s hs h => by linarith [M hs (fun x hx => (hdpsi x hx.1).hasDerivAt) h]
    have hP : ∀ t, 0 ≤ t → 0 < deriv psi t := by
      by_contra! h
      obtain ⟨t, ht, hdt⟩ := h
      have hb : BddBelow (Set.Ici 0 ∩ deriv psi ⁻¹' Set.Iic 0) := ⟨0, fun x hx => hx.1⟩
      have hT := (ContinuousOn.preimage_isClosed_of_isClosed (s := Set.Ici 0)
        (fun x hx => (hd2psi x hx).continuousAt.continuousWithinAt) isClosed_Ici
          isClosed_Iic).csInf_mem ⟨t, ht, hdt⟩ hb
      linarith [hT.2.out.out, hge _ hT.1 fun s hs => hpos s hs.1 fun x hx =>
        not_lt.1 fun h => (csInf_le hb ⟨hx.1.le, h.le⟩).not_gt (hx.2.trans_le hs.2)]
    have hnn : ∀ s, 0 ≤ s → 0 ≤ psi s := fun s hs => hpos s hs fun x hx => (hP x hx.1.le).le
    have hfin : ∀ r, 0 ≤ r → 1 - B ≤ deriv psi r ∧ deriv psi r ≤ 1 := fun r hr =>
      ⟨hge r hr fun s hs => hnn s hs.1, (hle 0 r le_rfl hr fun s hs => hnn s hs.1).trans_eq hdpsi0⟩
    have hA : Antitone fun r => deriv psi (max r 0) := fun a b h =>
      hle _ _ (le_max_right a 0) (max_le_max h le_rfl) fun s hs => hnn s hs.1
    have hb : BddBelow (Set.range fun r => deriv psi (max r 0)) :=
      ⟨1 - B, by rintro _ ⟨r, rfl⟩; exact (hfin _ (le_max_right r 0)).1⟩
    exact ⟨hfin, _, le_ciInf fun r => (hfin _ (le_max_right r 0)).1,
      (ciInf_le hb 0).trans (by simp [hdpsi0]), (tendsto_atTop_ciInf hA hb).congr'
        (Filter.eventually_atTop.2 ⟨0, fun r hr => congrArg (deriv psi) (max_eq_left hr)⟩)⟩
  · intro a ha
    exact ⟨fun r => ⟨rfl, by positivity⟩, fun hlim =>
      (by positivity : (0 : ℝ) < 1 / a ^ 2).ne' (tendsto_nhds_unique tendsto_const_nhds hlim)⟩
