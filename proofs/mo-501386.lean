import OMAStatements.S_mo_501386

namespace OMA.P501386

open OMA.S_mo_501386 MeasureTheory Set Filter Complex
open scoped ENNReal Topology InnerProductSpace

noncomputable abbrev Hilb := lp (fun _ : ℕ => ℂ) 2

noncomputable def wave (n : ℕ) (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*256^n*x : ℝ):ℂ)*I)

lemma waveNorm (n : ℕ) (x : ℝ) : ‖wave n x‖ = 1 := norm_exp_ofReal_mul_I _
lemma waveAdd (n : ℕ) (x y : ℝ) : wave n (x+y) = wave n x * wave n y := by
  unfold wave; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma waveConj (n : ℕ) (x : ℝ) : starRingEnd ℂ (wave n x) = wave n (-x) := by
  unfold wave
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1; push_cast; ring

lemma waveStep (n : ℕ) (x h : ℝ) :
    ‖wave n (x+h) - wave n x‖ ≤ 2*Real.pi*256^n*|h| := by
  rw [waveAdd,← mul_sub_one, norm_mul,waveNorm,one_mul]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*256^n*h)
  simpa [wave,mul_comm I,Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le] using hh

lemma geom {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) : Summable (fun i : ℕ => a^i) :=
  summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg ha])

noncomputable def feature (x : ℝ) : Hilb :=
  ⟨fun i => ((1/32 : ℝ)^i:ℝ) * wave i x, memℓp_gen (by
    apply (geom (a := (1/32:ℝ)^2) (by norm_num) (by norm_num)).congr
    intro i
    simp [norm_mul,waveNorm,Real.norm_eq_abs,abs_of_nonneg,← pow_mul, Nat.mul_comm])⟩

noncomputable def vector : Hilb :=
  ⟨fun i => ((3/4 : ℝ)^i:ℝ),memℓp_gen (by
    apply (geom (a := (3/4:ℝ)^2) (by norm_num) (by norm_num)).congr
    intro i
    simp [Real.norm_eq_abs,abs_of_nonneg,← pow_mul,Nat.mul_comm])⟩

noncomputable def series (a x : ℝ) : ℂ := ∑' i : ℕ, ((a^i : ℝ):ℂ) * wave i x

lemma seriesSummable {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) (x : ℝ) :
    Summable (fun i : ℕ => ((a^i : ℝ):ℂ) * wave i x) := by
  apply Summable.of_norm
  simpa [norm_mul,waveNorm,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha _)] using geom ha hb

lemma kernelEq (x y : ℝ) : ⟪feature y,feature x⟫_ℂ = series (1/1024) (x-y) := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change (inner ℂ ((((1/32:ℝ)^i:ℝ):ℂ) * wave i y) ((((1/32:ℝ)^i:ℝ):ℂ) * wave i x)) = _
  simp only [RCLike.inner_apply, map_mul,Complex.conj_ofReal,waveConj,sub_eq_add_neg,waveAdd]
  have h : ((((1/32:ℝ)^i:ℝ):ℂ)) * (((1/32:ℝ)^i:ℝ):ℂ) = (((1/1024:ℝ)^i:ℝ):ℂ) := by
    norm_cast; rw [← mul_pow]; norm_num
  linear_combination (wave i x * wave i (-y)) * h

lemma vectorEq (x : ℝ) : ⟪vector,feature x⟫_ℂ = series (3/128) x := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change (inner ℂ ((((3/4:ℝ)^i:ℝ):ℂ)) ((((1/32:ℝ)^i:ℝ):ℂ) * wave i x)) = _
  simp only [RCLike.inner_apply,Complex.conj_ofReal]
  have h : (((1/32:ℝ)^i:ℝ):ℂ) * (((3/4:ℝ)^i:ℝ):ℂ) = (((3/128:ℝ)^i:ℝ):ℂ) := by
    norm_cast; rw [← mul_pow]; norm_num
  linear_combination wave i x * h

lemma seriesLip (x h : ℝ) :
    ‖series (1/1024) (x+h) - series (1/1024) x‖ ≤ 4*Real.pi*|h| := by
  let u (i : ℕ) := (((1/1024:ℝ)^i:ℝ):ℂ) * (wave i (x+h)-wave i x)
  have hh (i : ℕ) : ‖u i‖ ≤ (2*Real.pi*|h|)*(1/4:ℝ)^i := by
    dsimp [u]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc _ ≤ (1/1024:ℝ)^i * (2*Real.pi*256^i*|h|) :=
           mul_le_mul_of_nonneg_left (waveStep i x h) (by positivity)
         _ = _ := by
           rw [show (1/4:ℝ)^i = (1/1024:ℝ)^i * 256^i by rw [← mul_pow]; norm_num]; ring
  have hs := (geom (a := 1/4) (by norm_num) (by norm_num)).mul_left (2*Real.pi*|h|)
  have hnorm : Summable (fun i => ‖u i‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) hh hs
  have he : series (1/1024) (x+h) - series (1/1024) x = ∑' i, u i := by
    rw [series,series,← (seriesSummable (by norm_num) (by norm_num) _).tsum_sub
      (seriesSummable (by norm_num) (by norm_num) _)]
    exact tsum_congr fun i => (mul_sub _ _ _).symm
  rw [he]
  calc _ ≤ ∑' i, ‖u i‖ := norm_tsum_le_tsum_norm hnorm
       _ ≤ ∑' i : ℕ, (2*Real.pi*|h|)*(1/4:ℝ)^i := hnorm.tsum_le_tsum hh hs
       _ ≤ _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                   nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg h)]

lemma kernelLip (p q : ℝ × ℝ) :
    ‖⟪feature q.2,feature q.1⟫_ℂ - ⟪feature p.2,feature p.1⟫_ℂ‖ ≤
    (8*Real.pi)*‖q-p‖ := by
  rw [kernelEq,kernelEq]
  have he : q.1-q.2 = p.1-p.2+((q.1-p.1)-(q.2-p.2)) := by ring
  rw [he]
  have h1 : |q.1-p.1| ≤ ‖q-p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (q-p)
  have h2 : |q.2-p.2| ≤ ‖q-p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (q-p)
  have hh := abs_sub (q.1-p.1) (q.2-p.2)
  have hz : 0 ≤ 2*‖q-p‖ - abs ((q.1-p.1)-(q.2-p.2)) := by linarith
  exact (seriesLip _ _).trans (by nlinarith [mul_nonneg Real.pi_pos.le hz])

noncomputable def decay := (2:ℝ)^(-(3/4:ℝ))
lemma decayPos : 0 < decay := Real.rpow_pos_of_pos (by norm_num) _
lemma halfLtDecay : 1/2 < decay := by
  rw [show (1/2:ℝ) = (2:ℝ)^(-(1:ℝ)) by norm_num [Real.rpow_neg]]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
lemma decayPow : decay^8 = 1/64 := by
  rw [decay,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Real.rpow_neg]

lemma kernelSob : localSob ((volume : Measure ℝ).prod volume) (Set.univ ×ˢ Set.univ) (3/4)
    (fun p : ℝ × ℝ => (⟪feature p.2,feature p.1⟫_ℂ).re) := by
  let F := fun p : ℝ × ℝ => (⟪feature p.2,feature p.1⟫_ℂ).re
  have hdiff (q p : ℝ × ℝ) : ‖F p-F q‖ ≤ (8*Real.pi)*‖p-q‖ :=
    (Complex.abs_re_le_norm _).trans (kernelLip q p)
  have hL : LipschitzWith ⟨8*Real.pi,by positivity⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm,dist_eq_norm]
    exact hdiff q p
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  intro K hK _
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hL.continuous.continuousOn
  constructor
  · apply MemLp.of_bound hL.continuous.aestronglyMeasurable M
    exact (ae_restrict_mem hK.measurableSet).mono (fun x hx => hM x hx)
  let T := (μ.restrict K) univ ^ (1/(2:ℝ))
  have hT : T ≠ ⊤ := by dsimp [T]; finiteness
  let C := 8*Real.pi*T.toReal
  let a := (1/2)/decay
  have ha : 0 ≤ a := div_nonneg (by norm_num) decayPos.le
  have hb : a < 1 := (div_lt_one decayPos).mpr halfLtDecay
  refine ⟨0,fun j => C*a^j,?_,?_⟩
  · apply ((geom (a := a^2) (sq_nonneg _) (by nlinarith)).mul_left (C^2)).congr
    intro j
    change C^2*(a^2)^j = (C*a^j)^2
    rw [mul_pow C (a^j),← pow_mul,← pow_mul,Nat.mul_comm 2 j]
  · intro j _ h hh
    have hfl : ⌊(3/4:ℝ)⌋₊ = 0 := by norm_num
    rw [hfl]
    have hpoint (x : ℝ × ℝ) : ‖diff h (0+1) F x‖ ≤ (8*Real.pi)*(1/2:ℝ)^j := by
      calc _ ≤ (8*Real.pi)*‖(x+h)-x‖ := hdiff _ _
           _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*Real.pi)
    apply (eLpNorm_mono_real (μ := μ.restrict K) hpoint).trans
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    change ‖(8*Real.pi)*(1/2:ℝ)^j‖ₑ * T ≤ ENNReal.ofReal (C*a^j*decay^j)
    rw [Real.enorm_of_nonneg (by positivity : 0 ≤ (8*Real.pi)*(1/2:ℝ)^j)]
    have he : C*a^j*decay^j = ((8*Real.pi)*(1/2:ℝ)^j)*T.toReal := by
      rw [mul_assoc,← mul_pow,show a*decay = 1/2 by dsimp [a]; exact div_mul_cancel₀ _ decayPos.ne']
      dsimp [C]; ring
    rw [he,ENNReal.ofReal_mul (show 0 ≤ 8*Real.pi*(1/2:ℝ)^j by positivity),ENNReal.ofReal_toReal hT]

noncomputable def lag (n : ℕ) : ℝ := 1/(2*256^n)
lemma lagPos (n : ℕ) : 0 < lag n := by unfold lag; positivity
lemma lagDyadic (n : ℕ) : lag n = (1/2:ℝ)^(8*n+1) := by
  rw [pow_succ,pow_mul]; unfold lag; norm_num [one_div,inv_pow]; ring <;> simp [one_div]

lemma flipWave (n : ℕ) : wave n (lag n) = -1 := by
  unfold wave
  rw [show 2*Real.pi*256^n*lag n = Real.pi by dsimp [lag]; field_simp]
  exact Complex.exp_pi_mul_I

lemma sameWave {i n : ℕ} (h : n < i) : wave i (lag n) = 1 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have he : i = n+(d+1) := by omega
  rw [he]
  unfold wave
  have hz : 2*Real.pi*256^(n+(d+1))*lag n = (128*256^d:ℕ)*(2*Real.pi) := by
    push_cast; rw [pow_add,pow_succ]; unfold lag; field_simp; ring
  rw [hz]
  push_cast
  convert Complex.exp_nat_mul_two_pi_mul_I (128*256^d) using 1
  push_cast; congr 1; ring

lemma lacunary (n : ℕ) (x : ℝ) : (3/128:ℝ)^n ≤
    ‖series (3/128) (x+lag n) - series (3/128) x‖ := by
  let a := (3/128:ℝ)
  let u (i : ℕ) := ((a^i:ℝ):ℂ) * (wave i (x+lag n)-wave i x)
  have ha : 0 < a := by norm_num [a]
  have hid : series a (x+lag n) - series a x = ∑ i ∈ Finset.range (n+1), u i := by
    rw [series,series,← (seriesSummable ha.le (by norm_num [a]) _).tsum_sub
      (seriesSummable ha.le (by norm_num [a]) _)]
    calc _ = ∑' i, u i := tsum_congr fun i => (mul_sub _ _ _).symm
         _ = _ := tsum_eq_sum (fun i hi => by
           have hl : n < i := by simpa using hi
           simp [u,waveAdd,sameWave hl])
  have hun : ‖u n‖ = 2*a^n := by
    dsimp [u]
    rw [waveAdd,flipWave]
    rw [show wave n x * (-1) - wave n x = (-2:ℂ)*wave n x by ring]
    simp [Complex.norm_mul, waveNorm,abs_of_nonneg (pow_nonneg ha.le _)]
    <;> ring
  have hui (i : ℕ) : ‖u i‖ ≤ (2*Real.pi*lag n)*6^i := by
    dsimp only [u]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le _)]
    calc _ ≤ a^i*(2*Real.pi*256^i*lag n) := by
                simpa [abs_of_pos (lagPos n)] using mul_le_mul_of_nonneg_left (waveStep i x (lag n)) (pow_nonneg ha.le i)
         _ = _ := by rw [show (6:ℝ)^i = a^i*256^i by rw [← mul_pow]; norm_num [a]]; ring
  have hsum : ‖∑ i ∈ Finset.range n, u i‖ ≤ a^n := by
    calc _ ≤ ∑ i ∈ Finset.range n, ‖u i‖ := norm_sum_le _ _
         _ ≤ ∑ i ∈ Finset.range n, (2*Real.pi*lag n)*6^i := Finset.sum_le_sum (fun i _ => hui i)
         _ = (2*Real.pi*lag n)*((6:ℝ)^n-1)/5 := by
             rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (6:ℝ) ≠ 1)]; ring
         _ ≤ a^n := by
           have hπ := Real.pi_lt_four
           have h6 : (6:ℝ)^n = a^n * 256^n := by rw [← mul_pow]; norm_num [a]
           unfold lag
           field_simp
           nlinarith [mul_nonneg (show 0 ≤ 5-Real.pi by linarith) (pow_nonneg (by norm_num : (0:ℝ) ≤ 6) n),Real.pi_pos]
  rw [show (3/128:ℝ) = a from rfl,hid,Finset.sum_range_succ]
  have hh := norm_sub_le ((∑ i ∈ Finset.range n, u i)+u n) (∑ i ∈ Finset.range n, u i)
  rw [add_sub_cancel_left,hun] at hh
  linarith

lemma continuousSeries : Continuous (series (3/128)) := by
  apply continuous_tsum (u := fun i : ℕ => (3/128:ℝ)^i)
  · intro i; unfold wave; fun_prop
  · exact geom (by norm_num) (by norm_num)
  · intro i x; simp [norm_mul,waveNorm,Real.norm_eq_abs,abs_of_nonneg]

noncomputable abbrev unitM := (volume : Measure ℝ).restrict (Icc 0 1)

lemma sobBounds {g : ℝ → ℝ} (hg : localSob volume univ (3/4) g) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℝ, ‖h‖ ≤ (1/2:ℝ)^j →
      eLpNorm (fun x => g (x+h)-g x) 2 unitM ≤ ENNReal.ofReal (decay^j) := by
  obtain ⟨_,N,b,hs,hb⟩ := hg (Icc 0 1) isCompact_Icc (subset_univ _)
  have hlim := hs.tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop N,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j hj hsq
  intro h hh
  have hx := hb j hj h hh
  have hfl : ⌊(3/4:ℝ)⌋₊ = 0 := by norm_num
  rw [hfl] at hx
  change (b j)^2 < 1 at hsq
  exact hx.trans (ENNReal.ofReal_le_ofReal (by
    change b j*decay^j ≤ decay^j
    exact mul_le_of_le_one_left (pow_nonneg decayPos.le _) (by nlinarith [sq_nonneg (b j-1)])))

lemma notBoth (hr : localSob volume univ (3/4) (fun x => (series (3/128) x).re))
    (hi : localSob volume univ (3/4) (fun x => (series (3/128) x).im)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sobBounds hr).and (sobBounds hi))
  let n := N+2
  let j := 8*n+1
  have hh : ‖lag n‖ ≤ (1/2:ℝ)^j := by rw [Real.norm_eq_abs,abs_of_pos (lagPos n),lagDyadic]
  have hj : N ≤ j := by dsimp [j,n]; omega
  let D (x : ℝ) := series (3/128) (x+lag n)-series (3/128) x
  have hd : Continuous D := (continuousSeries.comp (continuous_id.add continuous_const)).sub continuousSeries
  let R (x : ℝ) := |(D x).re|
  let J (x : ℝ) := |(D x).im|
  have hr' : eLpNorm R 2 unitM ≤ ENNReal.ofReal (decay^j) := by
    simpa [R,D,← Real.norm_eq_abs,eLpNorm_norm] using (hN j hj).1 _ hh
  have hi' : eLpNorm J 2 unitM ≤ ENNReal.ofReal (decay^j) := by
    simpa [J,D,← Real.norm_eq_abs,eLpNorm_norm] using (hN j hj).2 _ hh
  have hlow : ENNReal.ofReal ((3/128:ℝ)^n) ≤ eLpNorm (R+J) 2 unitM := by
    have hb := eLpNorm_mono_real (p := 2) (μ := unitM) (f := fun _ : ℝ => (3/128:ℝ)^n)
      (g := R+J) (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (3/128:ℝ)^n)]
        exact (lacunary n x).trans (Complex.norm_le_abs_re_add_abs_im _))
    simpa [eLpNorm_const' _ (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      unitM,Real.enorm_of_nonneg (by positivity : 0 ≤ (3/128:ℝ)^n)] using hb
  have hu := hlow.trans ((eLpNorm_add_le (Complex.continuous_re.comp hd).abs.aestronglyMeasurable (Complex.continuous_im.comp hd).abs.aestronglyMeasurable
    (by norm_num)).trans (add_le_add hr' hi'))
  rw [← ENNReal.ofReal_add (pow_nonneg decayPos.le _) (pow_nonneg decayPos.le _)] at hu
  have he := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (pow_nonneg decayPos.le j) (pow_nonneg decayPos.le j))).mp hu
  have hjd : decay^j = (1/64:ℝ)^n * decay := by rw [show j = 8*n+1 from rfl,pow_succ,pow_mul,decayPow]
  rw [hjd] at he
  have hdec : decay ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have heq : (3/128:ℝ)^n = (3/2:ℝ)^n * (1/64:ℝ)^n := by rw [← mul_pow]; norm_num
  rw [heq] at he
  have hpow : 2 < (3/2:ℝ)^n := by
    calc (2:ℝ) < (3/2:ℝ)^2 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [n]; omega)
  have hlt := mul_lt_mul_of_pos_right hpow (by positivity : 0 < (1/64:ℝ)^n)
  nlinarith [mul_nonneg (sub_nonneg.mpr hdec) (pow_nonneg (by norm_num : 0 ≤ (1/64:ℝ)) n)]

end OMA.P501386

open OMA.S_mo_501386 OMA.P501386 MeasureTheory Set Complex in
open scoped InnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501386.main) := by
  intro h
  letI := InnerProductSpace.rclikeToReal ℂ Hilb
  have hh := (h ℝ Hilb volume univ isOpen_univ feature (3/4) (by norm_num)).mpr kernelSob
  apply notBoth
  · simpa only [real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re,vectorEq] using hh vector
  · simpa only [real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re,inner_smul_left,Complex.conj_I,vectorEq,neg_mul,
      Complex.neg_re,Complex.I_mul_re,neg_neg] using hh (I • vector)

