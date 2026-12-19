import OMAStatements.S_mo_418747

-- Credit: @longvvy

open Filter Topology
open scoped NonUnitalContinuousFunctionalCalculus

theorem OMA.solution : type_of% @OMA.S_mo_418747.main := by
  intro A _ s hs hc hss M I _ hM hIM hclosed hleft hright x hx y hy z hz
  let t (u v w : A) := u * star v * w * s
  let w := t x y z
  have hw : w ∈ M := hM x hx y (hIM hy) z hz
  let b := star w * w
  let a := b * s
  have ha : IsSelfAdjoint a := by
    change star (b * s) = b * s
    rw [star_mul, hs.star_eq, (IsSelfAdjoint.star_mul_self w).star_eq, hc]
  have hsq : a ^ 2 = b ^ 2 := by
    calc
      (b * s) ^ 2 = b * (s * b) * s := by noncomm_ring
      _ = b ^ 2 := by rw [hc]; simp [pow_two, mul_assoc, hss]
  have wa : w * a ∈ I := by
    have h1 : t z z y ∈ I := hright z hz z hz y hy
    have h2 : t x y (t z z y) ∈ I := hright x hx y (hIM hy) _ h1
    have h3 : t (t x y (t z z y)) x w ∈ I := hleft _ h2 x hx w hw
    have he : t (t x y (t z z y)) x w = w * a := by
      have hcancel (p q : A) : p * s * q * s = p * q := by
        rw [mul_assoc p s q, hc]
        simp [mul_assoc, hss]
      let v := x * star y * z
      have h2e : t x y (t z z y) = x * star y * (z * star z * y) := by
        simp [t, mul_assoc, hss]
      have hbv : b = star v * v := by
        change star (v * s) * (v * s) = star v * v
        rw [star_mul, hs.star_eq]
        calc
          _ = 1 * s * (star v * v) * s := by noncomm_ring
          _ = _ := by rw [hcancel, one_mul]
      calc
        t (t x y (t z z y)) x w = (x * star y * (z * star z * y)) * star x * v := by
          rw [h2e]
          change (x * star y * (z * star z * y)) * star x * (v * s) * s = _
          simp [mul_assoc, hss]
        _ = v * (star v * v) := by simp [v, star_mul, star_star, mul_assoc]
        _ = w * a := by
          rw [← hbv]
          change v * b = (v * s) * (b * s)
          exact (hcancel v b).symm.trans (mul_assoc (v * s) b s)
    exact he ▸ h3
  let S : NonUnitalStarSubalgebra ℂ A :=
    { carrier := {d | (∀ v ∈ I, v * d ∈ I) ∧ (∀ v ∈ I, v * star d ∈ I) ∧
        w * d ∈ I ∧ w * star d ∈ I}
      zero_mem' := by simp
      add_mem' := by
        rintro d e ⟨d₁, d₂, d₃, d₄⟩ ⟨e₁, e₂, e₃, e₄⟩
        simp only [Set.mem_ofPred_eq, star_add, mul_add]
        exact ⟨fun v hv => I.add_mem (d₁ v hv) (e₁ v hv),
          fun v hv => I.add_mem (d₂ v hv) (e₂ v hv), I.add_mem d₃ e₃, I.add_mem d₄ e₄⟩
      mul_mem' := by
        rintro d e ⟨d₁, d₂, d₃, d₄⟩ ⟨e₁, e₂, e₃, e₄⟩
        simp only [Set.mem_ofPred_eq, star_mul, ← mul_assoc]
        exact ⟨fun v hv => e₁ _ (d₁ v hv), fun v hv => d₂ _ (e₂ v hv), e₁ _ d₃, d₂ _ e₄⟩
      smul_mem' := by
        rintro c d ⟨d₁, d₂, d₃, d₄⟩
        simp only [Set.mem_ofPred_eq, star_smul, mul_smul_comm]
        exact ⟨fun v hv => I.smul_mem c (d₁ v hv), fun v hv => I.smul_mem (star c) (d₂ v hv),
          I.smul_mem c d₃, I.smul_mem (star c) d₄⟩
      star_mem' := by
        rintro d ⟨d₁, d₂, d₃, d₄⟩
        exact ⟨d₂, by simpa only [star_star] using d₁, d₄, by simpa only [star_star] using d₃⟩ }
  have hS : IsClosed (S : Set A) := by
    suffices IsClosed ((⋂ (v : A) (_ : v ∈ I), (fun d => v * d) ⁻¹' (I : Set A)) ∩
      ((⋂ (v : A) (_ : v ∈ I), (fun d => v * star d) ⁻¹' (I : Set A)) ∩
        ((fun d => w * d) ⁻¹' (I : Set A) ∩ (fun d => w * star d) ⁻¹' (I : Set A)))) by
      convert this using 1
      ext d
      change (_ ∧ _ ∧ _ ∧ _) ↔ _
      simp
    exact (isClosed_iInter fun v => isClosed_iInter fun _ => hclosed.preimage (by fun_prop)).inter
      ((isClosed_iInter fun v => isClosed_iInter fun _ => hclosed.preimage (by fun_prop)).inter
        ((hclosed.preimage (by fun_prop)).inter (hclosed.preimage (by fun_prop))))
  have haS : a ∈ S := by
    have hv (v : A) (hv : v ∈ I) : v * a ∈ I := by
      simpa only [a, b, mul_assoc] using hleft v hv w hw w hw
    exact ⟨hv, by simpa only [ha.star_eq] using hv, wa, by simpa only [ha.star_eq] using wa⟩
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hbS : b ∈ S := by
    have : IsClosed (S : Set A) := hS
    have haa : a ^ 2 ∈ S := by
      rw [pow_two]
      exact mul_mem haS haS
    have hh : CFC.sqrt (a ^ 2) ∈ S := by
      have hpos : 0 ≤ a ^ 2 := ha.sq_nonneg
      rw [CFC.sqrt_eq_real_sqrt _ hpos]
      exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt haa
    rwa [hsq, CFC.sqrt_sq b (star_mul_self_nonneg w)] at hh
  let : CompleteSpace S := hS.completeSpace_coe
  let : PartialOrder S := CStarAlgebra.spectralOrder S
  let : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
  let l := CStarAlgebra.approximateUnit S
  have hl := CStarAlgebra.increasingApproximateUnit S
  let : l.NeBot := hl.neBot
  have hmul : Tendsto (fun e : S => b * (e : A)) l (𝓝 b) :=
    (continuous_subtype_val.tendsto (⟨b, hbS⟩ : S)).comp
      (hl.tendsto_mul_left (⟨b, hbS⟩ : S))
  have hdiff : Tendsto (fun e : S => b - b * (e : A)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b)).sub hmul
  have hnorm : Tendsto (fun e : S => ‖w - w * (e : A)‖) l (𝓝 0) := by
    refine squeeze_zero' (g := fun e : S => Real.sqrt (2 * ‖b - b * (e : A)‖))
      (.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hl.eventually_norm] with e he
      change ‖(e : A)‖ ≤ 1 at he
      have hstar : star (w - w * (e : A)) * (w - w * (e : A)) =
          (b - b * (e : A)) - star (e : A) * (b - b * (e : A)) := by
        simp only [star_sub, star_mul, b]
        noncomm_ring
      have hh : ‖w - w * (e : A)‖ ^ 2 ≤ 2 * ‖b - b * (e : A)‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, hstar]
        refine (norm_sub_le _ _).trans ?_
        have hh' := norm_mul_le (star (e : A)) (b - b * (e : A))
        rw [norm_star] at hh'
        nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (b - b * (e : A)))]
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hh
    · have hscaled : Tendsto (fun e : S => 2 * ‖b - b * (e : A)‖) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hdiff.norm
      have hsqrt : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
      exact hsqrt.comp hscaled
  have hlim : Tendsto (fun e : S => w * (e : A)) l (𝓝 w) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_sub_rev] using hnorm)
  exact hclosed.mem_of_tendsto hlim (.of_forall fun e : S => e.property.2.2.1)

