import OMAStatements.S_mo_172100

open OMA.S_mo_172100
open Complex MeasureTheory Set

lemma oma_congr {α E : Type} [AddCommMonoid E] [TopologicalSpace E]
    {f g : α → E} {s : E} (h : HasSum f s) (he : ∀ i, f i = g i) : HasSum g s := by
  rw [← funext he]
  exact h

lemma oma_mul {α β : Type} {f : α → ℂ} {g : β → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) : HasSum (fun p : α × β => f p.1 * g p.2) (s*t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

noncomputable def omaE (c : ℂ) (j : ℕ) : ℂ := c ^ j / (j.factorial : ℂ)

lemma oma_exp (c : ℂ) : HasSum (omaE c) (Complex.exp c) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  change HasSum (omaE c) (∑' n, omaE c n)
  apply Summable.hasSum
  apply (Real.summable_pow_div_factorial ‖c‖).of_norm_bounded
  intro j
  simp [omaE, norm_pow]

noncomputable def omaFib (n : ℤ) : ℕ ≃ {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = n} where
  toFun j := ⟨(j + n.toNat, j + (-n).toNat), by dsimp; omega⟩
  invFun p := min p.val.1 p.val.2
  left_inv j := by dsimp; omega
  right_inv p := by
    obtain ⟨⟨a,b⟩, h⟩ := p
    dsimp at h
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

lemma oma_group {α β : Type} {f : α → ℂ} {g : β → ℂ} {s : ℂ} (h : HasSum f s)
    (p : α → β) (hf : ∀ b : β, HasSum (fun a : {a // p a = b} => f a.val) (g b)) : HasSum g s := by
  have he : g = fun b => ∑' a : {a // p a = b}, f a.val := funext fun b => (hf b).tsum_eq.symm
  rw [he]
  exact h.tsum_fiberwise p

noncomputable def omaTerm (y : ℝ) (j d : ℕ) : ℝ :=
  (-1 : ℝ)^j * (y / 2)^(2*j+d) / ((j.factorial : ℝ) * ((j+d).factorial : ℝ))

lemma oma_BesselTerm (y : ℝ) (j d : ℕ) :
    omaE ((y : ℂ) / 2) (j+d) * omaE (-(y : ℂ) / 2) j = (omaTerm y j d : ℂ) := by
  unfold omaTerm
  push_cast
  rw [omaE, omaE, neg_div, neg_pow, show 2*j+d = j+(j+d) by omega, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma oma_BesselTermNeg (y : ℝ) (j d : ℕ) :
    omaE ((y : ℂ) / 2) j * omaE (-(y : ℂ) / 2) (j+d) =
      (-1 : ℂ)^d * (omaTerm y j d : ℂ) := by
  rw [← oma_BesselTerm, neg_div]
  unfold omaE
  rw [neg_pow ((y : ℂ)/2) (j+d), neg_pow ((y : ℂ)/2) j, pow_add (-1 : ℂ) j d]
  simp only [div_eq_mul_inv]
  ring

lemma oma_BessNegFinish (y : ℝ) (n : ℤ)
    (hS : Summable (fun i => (-1 : ℂ)^n.natAbs * (omaTerm y i n.natAbs : ℂ))) :
    HasSum (fun j => (-1 : ℂ)^n.natAbs * (omaTerm y j n.natAbs : ℂ))
      ((-1 : ℂ)^n.natAbs * (↑(∑' j, omaTerm y j n.natAbs) : ℂ)) := by
  have hT : Summable (fun j => (omaTerm y j n.natAbs : ℂ)) := by
    have hh := hS.mul_left (((-1 : ℂ)^n.natAbs)⁻¹)
    have hnz : (-1 : ℂ)^n.natAbs ≠ 0 := pow_ne_zero _ (by norm_num)
    simpa only [← mul_assoc, inv_mul_cancel₀ hnz, one_mul] using hh
  have hR : Summable (fun j => omaTerm y j n.natAbs) := (hT.map Complex.reCLM Complex.reCLM.continuous).congr (fun j => by simp)
  exact (Complex.hasSum_ofReal.2 hR.hasSum).mul_left _

lemma oma_bessFib (y : ℝ) (n : ℤ) :
    HasSum (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = n} =>
      omaE ((y : ℂ)/2) p.val.1 * omaE (-(y : ℂ)/2) p.val.2) (besselJInt n y : ℂ) := by
  let f : ℕ × ℕ → ℂ := fun p => omaE ((y : ℂ)/2) p.1 * omaE (-(y : ℂ)/2) p.2
  have hs : Summable f := (oma_mul (oma_exp _) (oma_exp _)).summable
  have hS := ((omaFib n).summable_iff).2 (hs.subtype {p | (p.1 : ℤ) - p.2 = n})
  apply ((omaFib n).hasSum_iff).1
  change HasSum (fun j : ℕ => omaE ((y : ℂ)/2) (j+n.toNat) * omaE (-(y : ℂ)/2) (j+(-n).toNat)) _
  change Summable (fun j : ℕ => omaE ((y : ℂ)/2) (j+n.toNat) * omaE (-(y : ℂ)/2) (j+(-n).toNat)) at hS
  unfold besselJInt
  by_cases hn : n < 0
  · have h1 : n.toNat = 0 := by omega
    have h2 : (-n).toNat = n.natAbs := by have := Int.natCast_natAbs n; rw [abs_of_neg hn] at this; omega
    simp only [h1,h2,add_zero,oma_BesselTermNeg] at hS ⊢
    rw [if_pos hn, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    exact oma_BessNegFinish y n hS
  · have h1 : (-n).toNat = 0 := by omega
    have h2 : n.toNat = n.natAbs := by have := Int.natAbs_of_nonneg (show 0 ≤ n by omega); omega
    simp only [h1,h2,add_zero,oma_BesselTerm] at hS ⊢
    rw [if_neg hn]
    have hT : Summable (fun j => omaTerm y j n.natAbs) := (hS.map Complex.reCLM Complex.reCLM.continuous).congr (fun j => by simp)
    exact Complex.hasSum_ofReal.2 hT.hasSum

lemma oma_Esplit (u z : ℂ) (hz : z ≠ 0) (i j : ℕ) :
    omaE (u*z) i * omaE (-u/z) j =
    (omaE u i * omaE (-u) j) * z ^ ((i : ℤ) - j) := by
  simp only [omaE, zpow_sub₀ hz, zpow_natCast, mul_pow, div_eq_mul_inv]
  ring

noncomputable def omaG (y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((y : ℂ) / 2) * z + (-((y : ℂ) / 2)) / z)

lemma oma_bessel (y : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => (besselJInt n y : ℂ) * z ^ n) (omaG y z) := by
  let u : ℂ := (y : ℂ)/2
  have h := oma_mul (oma_exp (u*z)) (oma_exp (-u/z))
  unfold omaG
  rw [Complex.exp_add]
  refine oma_group h (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) ?_
  intro n
  refine oma_congr ((oma_bessFib y n).mul_right (z^n)) ?_
  intro p
  change omaE u p.val.1 * omaE (-(y : ℂ)/2) p.val.2 * z^n = _
  rw [neg_div, oma_Esplit u z hz, p.property]

lemma oma_cnz {r : ℝ} (hr : 0 < r) (t : ℝ) : circleMap 0 r t ≠ 0 := by
  intro h
  have hh := norm_circleMap_zero r t
  rw [h, norm_zero, abs_of_pos hr] at hh
  exact hr.ne hh

lemma oma_zp {r : ℝ} (hr : 0 < r) (n : ℤ) :
    Continuous (fun t => circleMap 0 r t ^ n) :=
  (continuous_circleMap 0 r).zpow₀ n (fun t => Or.inl (oma_cnz hr t))

lemma oma_Rnorm {r : ℝ} (a : ℂ) (k : ℤ) (t : ℝ) :
    ‖a * circleMap 0 r t ^ k‖ = ‖a * (r : ℂ) ^ k‖ := by
  simp [norm_zpow, norm_circleMap_zero, norm_real, Real.norm_eq_abs]

lemma oma_normInt {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    normalizedCircleIntegral r f = (∫ t in (0 : ℝ)..2 * Real.pi, f (circleMap 0 r t)) / (2 * (Real.pi : ℂ)) := by
  unfold normalizedCircleIntegral circleIntegral
  simp only [deriv_circleMap, smul_eq_mul]
  have he : ∀ t : ℝ, circleMap 0 r t * I * (f (circleMap 0 r t) / circleMap 0 r t) = I * f (circleMap 0 r t) := by
    intro t
    field_simp [oma_cnz hr t]
  simp_rw [he, intervalIntegral.integral_const_mul]
  field_simp [I_ne_zero]

lemma oma_integrate {ι : Type} [Countable ι] {r : ℝ} (hr : 0 < r)
    {f : ι → ℂ → ℂ} {F : ℂ → ℂ} {b : ι → ℝ} (hb : Summable b)
    (hc : ∀ i, Continuous fun t : ℝ => f i (circleMap 0 r t))
    (hle : ∀ i t, ‖f i (circleMap 0 r t)‖ ≤ b i)
    (hs : ∀ t, HasSum (fun i => f i (circleMap 0 r t)) (F (circleMap 0 r t))) :
    HasSum (fun i => normalizedCircleIntegral r (f i)) (normalizedCircleIntegral r F) := by
  simp only [oma_normInt hr]
  apply HasSum.div_const
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => b i)
    (fun i => (hc i).aestronglyMeasurable)
    (fun i => ae_of_all _ fun t _ => hle i t)
    (ae_of_all _ fun _ _ => hb) intervalIntegrable_const (ae_of_all _ fun t _ => hs t)

lemma oma_monomial {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℤ) :
    normalizedCircleIntegral r (fun z => c * z ^ n) = if n = 0 then c else 0 := by
  unfold normalizedCircleIntegral
  have he : circleIntegral (fun z => c * z ^ n / z) 0 r =
      circleIntegral (fun z => c * (z - 0) ^ (n-1)) 0 r := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz0 : z ≠ 0 := by intro h; exact hr.ne (by simpa [h] using hn)
    simp [zpow_sub₀ hz0, div_eq_mul_inv, mul_assoc]
  rw [he, circleIntegral.integral_const_mul]
  split_ifs with h
  · subst n
    simp only [zero_sub, zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
    rw [mul_div_cancel_right₀ _ (by exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) I_ne_zero)]
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega)]
    simp

set_option maxHeartbeats 600000 in
lemma oma_laurent {ι : Type} [Countable ι] {r : ℝ} (hr : 0 < r)
    (c : ι → ℂ) (d : ι → ℤ) (F : ℂ → ℂ)
    (hb : Summable (fun i => ‖c i * (r : ℂ) ^ d i‖))
    (hs : ∀ t, HasSum (fun i => c i * circleMap 0 r t ^ d i) (F (circleMap 0 r t))) :
    HasSum (fun i => if d i = 0 then c i else 0) (normalizedCircleIntegral r F) := by
  refine oma_congr (oma_integrate (f := fun i z => c i * z ^ d i) (F := F) hr hb ?_ ?_ hs) ?_
  · intro i
    exact continuous_const.mul (oma_zp hr (d i))
  · intro i t
    exact (oma_Rnorm (c i) (d i) t).le
  · intro i
    exact oma_monomial hr (c i) (d i)

noncomputable def omaC (m : ℤ) (u v : ℝ) (k : ℤ) : ℂ :=
  (besselJInt (k+m) u : ℂ) * (besselJInt k v : ℂ)

noncomputable def omaDiag (m : ℤ) : ℤ ≃ {p : ℤ × ℤ // p.1 - p.2 = m} where
  toFun k := ⟨(k+m,k), by dsimp; omega⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨i,j⟩,h⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · dsimp at h ⊢; omega
    · rfl

set_option maxHeartbeats 800000 in
lemma oma_graf (m : ℤ) (u v : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℤ => omaC m u v k * z^k) (grafGenerating m u v z) := by
  classical
  let c : ℤ × ℤ → ℂ := fun p => (besselJInt p.1 u : ℂ) * ((besselJInt p.2 v : ℂ) * z^p.2)
  let d : ℤ × ℤ → ℤ := fun p => p.1 - p.2 - m
  have hB : Summable fun p => ‖c p * ((1 : ℝ) : ℂ)^d p‖ := by
    simpa only [Complex.ofReal_one, one_zpow, mul_one, c] using
      (oma_bessel u (z := 1) one_ne_zero).summable.norm.mul_norm (oma_bessel v hz).summable.norm
  let F : ℂ → ℂ := fun w => Complex.exp ((((u : ℂ) - (v : ℂ) / z) * w + ((v : ℂ) * z - u) / w) / 2) * w^(-m)
  change HasSum _ (normalizedCircleIntegral 1 F)
  have h := oma_laurent (by norm_num : 0 < (1 : ℝ)) c d F hB ?_
  · have hd : HasSum (fun p : {p : ℤ × ℤ // p.1 - p.2 = m} => c p.val) (normalizedCircleIntegral 1 F) := by
      exact (hasSum_subtype_iff_indicator (f := c) (s := {p | p.1 - p.2 = m})).mpr
        (oma_congr h (fun p => by simp [d, Set.indicator, sub_eq_zero]))
    apply oma_congr ((omaDiag m).hasSum_iff.mpr hd)
    intro k
    change (besselJInt (k+m) u : ℂ) * ((besselJInt k v : ℂ) * z^k) = omaC m u v k * z^k
    exact (mul_assoc _ _ _).symm
  · intro t
    let w := circleMap 0 1 t
    have hw : w ≠ 0 := oma_cnz (by norm_num : 0 < (1 : ℝ)) t
    have hs := (oma_mul (oma_bessel u hw) (oma_bessel v (div_ne_zero hz hw))).mul_right (w^(-m))
    have he : omaG u w * omaG v (z/w) =
        Complex.exp ((((u : ℂ) - (v : ℂ) / z) * w + ((v : ℂ) * z - u) / w) / 2) := by
      unfold omaG
      rw [← Complex.exp_add]
      congr 1
      field_simp [hz, hw]
      ring
    rw [he] at hs
    refine oma_congr hs ?_
    intro p
    change ((besselJInt p.1 u : ℂ) * w^p.1) * ((besselJInt p.2 v : ℂ) * (z/w)^p.2) * w^(-m) = c p * w^d p
    rw [div_zpow]
    simp only [d, zpow_sub₀ hw, div_eq_mul_inv, zpow_neg, c]
    ring

section
variable {r : ℝ} {F : ℂ → ℂ} {c : ℤ → ℂ}

set_option maxHeartbeats 600000 in
lemma oma_coeff (hr : 0 < r)
    (hg : ∀ t, HasSum (fun k : ℤ => c k * circleMap 0 r t ^ k) (F (circleMap 0 r t)))
    (hb : Summable fun k => ‖c k * (r : ℂ)^k‖) (n : ℤ) :
    normalizedCircleIntegral r (fun z => F z * z ^ (-n)) = c n := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hb' : Summable fun k => ‖c k * (r : ℂ) ^ (k-n)‖ := by
    simpa only [zpow_sub₀ hr0, div_eq_mul_inv, ← mul_assoc, norm_mul, norm_inv] using
      hb.mul_right (‖(r : ℂ)^n‖⁻¹)
  have h := oma_laurent hr c (fun k => k-n) (fun z => F z * z^(-n)) hb' (fun t => by
    simpa only [zpow_sub₀ (oma_cnz hr t), div_eq_mul_inv, ← mul_assoc, zpow_neg] using
      (hg t).mul_right (circleMap 0 r t ^ (-n)))
  have hs : HasSum (fun i : ℤ => if i-n=0 then c i else 0) _ :=
    hasSum_single n (fun k hk => by simp [sub_eq_zero, hk])
  exact h.unique (by simpa using hs)

set_option maxHeartbeats 1000000 in
lemma oma_tail (hr : 0 < r)
    (hg : ∀ t, HasSum (fun k : ℤ => c k * circleMap 0 r t ^ k) (F (circleMap 0 r t)))
    (hb : Summable fun k => ‖c k * (r : ℂ)^k‖)
    {q : ℝ} (hq : 0 < q) (e : ℤ) (d : ℕ) (hlt : q * r^(-e) < 1) :
    HasSum (fun n : ℕ => (q : ℂ)^(d+n) * c (e * ↑(d+n)))
      (normalizedCircleIntegral r (fun z => F z * ((q : ℂ) * z^(-e))^d / (1 - (q : ℂ) * z^(-e)))) := by
  let b : ℤ → ℝ := fun k => ‖c k * (r : ℂ)^k‖
  let M : ℝ := ∑' k, b k
  let s : ℝ := q * r^(-e)
  have hsn : 0 ≤ s := by dsimp [s]; positivity
  have hgeom := summable_geometric_of_lt_one hsn hlt
  have hcont : Continuous (fun t => F (circleMap 0 r t)) := by
    have he : (fun t => F (circleMap 0 r t)) = fun t => ∑' k : ℤ, c k * circleMap 0 r t ^ k :=
      funext fun t => (hg t).tsum_eq.symm
    rw [he]
    exact continuous_tsum (fun k => continuous_const.mul (oma_zp hr k)) hb
      (fun k t => (oma_Rnorm (c k) k t (r := r)).le)
  have hF : ∀ t, ‖F (circleMap 0 r t)‖ ≤ M := by
    intro t
    rw [← (hg t).tsum_eq]
    simpa only [oma_Rnorm] using norm_tsum_le_tsum_norm (f := fun k => c k * circleMap 0 r t ^ k)
      (by simpa only [oma_Rnorm] using hb)
  have hqz : ∀ t, ‖(q : ℂ) * circleMap 0 r t ^ (-e)‖ = s := by
    intro t
    simp [s, norm_zpow, norm_circleMap_zero, norm_real, Real.norm_eq_abs, abs_of_pos hq, abs_of_pos hr]
  have hbound : Summable (fun n : ℕ => M * s^(d+n)) := by
    simpa only [pow_add, ← mul_assoc] using hgeom.mul_left (M * s^d)
  refine oma_congr (oma_integrate hr (f := fun (n : ℕ) z => F z * ((q : ℂ) * z ^ (-e))^(d+n))
    (F := fun z => F z * ((q : ℂ) * z^(-e))^d / (1 - (q : ℂ) * z^(-e))) hbound ?_ ?_ ?_) ?_
  · intro n
    exact hcont.mul ((continuous_const.mul (oma_zp hr (-e))).pow _)
  · intro n t
    rw [norm_mul, norm_pow, hqz]
    exact mul_le_mul_of_nonneg_right (hF t) (pow_nonneg hsn _)
  · intro t
    let z := circleMap 0 r t
    have hh : ‖(q : ℂ) * z^(-e)‖ < 1 := (hqz t).trans_lt hlt
    simpa only [pow_add, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hh).mul_left (F z * ((q : ℂ) * z^(-e))^d)
  · intro n
    rw [← oma_coeff hr hg hb (e * ↑(d+n)), oma_normInt hr, oma_normInt hr, ← mul_div_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [mul_pow, ← zpow_natCast (circleMap 0 r t ^ (-e)), ← zpow_mul, ← neg_mul]
    ring

end

noncomputable def omaUp (U : ℤ) : ℕ ≃ {k : ℤ // U < k} where
  toFun n := ⟨U + 1 + n, by omega⟩
  invFun k := (k.val-U-1).toNat
  left_inv n := by dsimp; omega
  right_inv k := by apply Subtype.ext; have := k.property; dsimp; omega

noncomputable def omaLo (L : ℤ) : ℕ ≃ {k : ℤ // k < L} where
  toFun n := ⟨L - 1 - n, by omega⟩
  invFun k := (L-1-k.val).toNat
  left_inv n := by dsimp; omega
  right_inv k := by apply Subtype.ext; have := k.property; dsimp; omega

lemma oma_assemble (L U : ℤ) (hLU : L ≤ U) (f : ℤ → ℝ) (s t : ℝ)
    (hs : HasSum (fun n : ℕ => f (U + 1 + n)) s)
    (ht : HasSum (fun n : ℕ => f (L - 1 - n)) t) :
    HasSum f ((Finset.Icc L U).sum f + s + t) := by
  classical
  have h1 : HasSum (Set.indicator {k | U < k} f) s :=
    hasSum_subtype_iff_indicator.mp ((omaUp U).hasSum_iff.mp hs)
  have h2 : HasSum (Set.indicator {k | k < L} f) t :=
    hasSum_subtype_iff_indicator.mp ((omaLo L).hasSum_iff.mp ht)
  have h0 : HasSum (Set.indicator (↑(Finset.Icc L U) : Set ℤ) f) ((Finset.Icc L U).sum f) :=
    hasSum_subtype_iff_indicator.mp ((Finset.Icc L U).hasSum f)
  refine oma_congr ((h0.add h1).add h2) ?_
  intro k
  by_cases hu : U < k
  · have hf : k ∉ Finset.Icc L U := fun h => (not_le_of_gt hu) (Finset.mem_Icc.mp h).2
    simp only [indicator_of_notMem hf, indicator_of_mem (show k ∈ {k | U < k} from hu),
      indicator_of_notMem (show k ∉ {k | k < L} by change ¬ k < L; omega), zero_add, add_zero]
  · by_cases hl : k < L
    · have hf : k ∉ Finset.Icc L U := fun h => (not_le_of_gt hl) (Finset.mem_Icc.mp h).1
      simp only [indicator_of_notMem hf, indicator_of_notMem (show k ∉ {k | U < k} from hu),
        indicator_of_mem (show k ∈ {k | k < L} from hl), zero_add]
    · have hf : k ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [indicator_of_mem hf, indicator_of_notMem (show k ∉ {k | U < k} from hu),
        indicator_of_notMem (show k ∉ {k | k < L} from hl), add_zero]

lemma oma_weightUp (A B : ℝ) (ha : 0 < A) (l k : ℤ) (h1 : l ≤ k) (h2 : 0 ≤ k) :
    A^(-l) * (A*B)^k.natAbs = A^(l-k).natAbs * B^k.natAbs := by
  have h3 : (↑(l-k).natAbs : ℤ) = k-l := by rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]; omega
  rw [mul_pow, ← mul_assoc, ← zpow_natCast A, ← zpow_add₀ ha.ne', Int.natAbs_of_nonneg h2,
    ← zpow_natCast A, h3]
  congr 2
  omega

lemma oma_weightLo (A B : ℝ) (ha : 0 < A) (l k : ℤ) (h1 : k ≤ l) (h2 : k ≤ 0) :
    A^l * (A*B)^k.natAbs = A^(l-k).natAbs * B^k.natAbs := by
  rw [mul_pow, ← mul_assoc, ← zpow_natCast A, ← zpow_add₀ ha.ne', Int.natCast_natAbs, abs_of_nonpos h2,
    ← zpow_natCast A, Int.natAbs_of_nonneg (by omega : 0 ≤ l-k), sub_eq_add_neg]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_172100.main := by
  intro l m A B a b x hA hB ha hb hx
  let q : ℝ := A*B
  let L : ℤ := min 0 l
  let U : ℤ := max 0 l
  let f : ℤ → ℝ := fun k => A^(l-k).natAbs * B^k.natAbs * besselJInt (k+m) (a*x) * besselJInt k (b*x)
  let F : ℂ → ℂ := grafGenerating m ((a*x : ℝ) : ℂ) ((b*x : ℝ) : ℂ)
  let c : ℤ → ℂ := omaC m (a*x) (b*x)
  have hL0 : L ≤ 0 := min_le_left _ _
  have hLl : L ≤ l := min_le_right _ _
  have hU0 : 0 ≤ U := le_max_left _ _
  have hUl : l ≤ U := le_max_right _ _
  have hq : 0 < q := mul_pos hA hB
  have hg : ∀ {z : ℂ}, z ≠ 0 → HasSum (fun k : ℤ => c k * z^k) (F z) :=
    fun hz => oma_graf m (a*x) (b*x) hz
  have ht : ∀ {r : ℝ} (hr : 0 < r) (e : ℤ) (d : ℕ), q*r^(-e) < 1 →
      HasSum (fun n : ℕ => (q : ℂ)^(d+n) * c (e * ↑(d+n)))
        (normalizedCircleIntegral r (fun z => F z * ((q : ℂ) * z^(-e))^d / (1 - (q : ℂ) * z^(-e)))) := by
    intro r hr e d hlt
    exact oma_tail hr (fun t => hg (oma_cnz hr t)) (hg (ofReal_ne_zero.mpr hr.ne')).summable.norm hq e d hlt
  change HasSum f ((Finset.Icc L U).sum f +
    A^(-l) * (normalizedCircleIntegral (2*q) (fun z => F z * ((q : ℂ)/z)^(U+1).toNat / (1-(q : ℂ)/z))).re +
    A^l * (normalizedCircleIntegral (1/(2*q)) (fun z => F z * ((q : ℂ)*z)^(1-L).toNat / (1-(q : ℂ)*z))).re)
  apply oma_assemble L U (hL0.trans hU0)
  · let d := (U+1).toNat
    have hd : (d : ℤ) = U+1 := Int.toNat_of_nonneg (by omega)
    have hlt : q * (2*q)^(-(1 : ℤ)) < 1 := by
      rw [zpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    have h := (Complex.hasSum_re (ht (by positivity : 0 < 2*q) 1 d hlt)).mul_left (A^(-l))
    simp only [one_mul, zpow_neg_one, ← div_eq_mul_inv] at h
    refine oma_congr h ?_
    intro n
    let k : ℤ := U+1+n
    have hk : ((d+n : ℕ) : ℤ) = k := by push_cast; rw [hd]
    have hkn : k.natAbs = d+n := by have := Int.natAbs_of_nonneg (show 0 ≤ k by dsimp [k]; omega); omega
    change A^(-l) * (((q : ℂ)^(d+n)) * c ↑(d+n)).re = f k
    rw [hk, ← hkn]
    dsimp only [c, omaC, f]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc,
      ← mul_assoc, oma_weightUp A B hA l k (by dsimp [k]; omega) (by dsimp [k]; omega)]
  · let d := (1-L).toNat
    have hd : (d : ℤ) = 1-L := Int.toNat_of_nonneg (by omega)
    have hlt : q * (1/(2*q))^(-(-1 : ℤ)) < 1 := by
      rw [neg_neg, zpow_one, mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have h := (Complex.hasSum_re (ht (by positivity : 0 < 1/(2*q)) (-1) d hlt)).mul_left (A^l)
    simp only [neg_one_mul, neg_neg, zpow_one] at h
    refine oma_congr h ?_
    intro n
    let k : ℤ := L-1-n
    have hk : -((d+n : ℕ) : ℤ) = k := by push_cast; rw [hd]; dsimp [k]; omega
    have hkn : k.natAbs = d+n := by have := Int.natCast_natAbs k; rw [abs_of_nonpos (by dsimp [k]; omega)] at this; omega
    change A^l * (((q : ℂ)^(d+n)) * c (-↑(d+n))).re = f k
    rw [hk, ← hkn]
    dsimp only [c, omaC, f]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc,
      ← mul_assoc, oma_weightLo A B hA l k (by dsimp [k]; omega) (by dsimp [k]; omega)]
