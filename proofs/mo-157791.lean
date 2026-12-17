import OMAStatements.S_mo_157791
open OMA.S_mo_157791
open MeasureTheory ProbabilityTheory Set
open Filter
open scoped ENNReal Topology

private lemma mo_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s t : Set ℝ) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private lemma mo_conv (μ ν : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (Measure.conv μ ν).real s =
      (μ.prod ν).real ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) := by
  exact congrArg ENNReal.toReal (Measure.map_apply (measurable_fst.add measurable_snd) hs)

private lemma mo_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Ioi t) = 1 - cdf μ t := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real]
  simp [measureReal_def]

private lemma mo_sum_bounds (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ ν = ρ) (x : ℝ) :
    cdf μ x * cdf ν x ≤ cdf ρ (2*x) ∧ cdf ρ (2*x) ≤ cdf μ x + cdf ν x := by
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, ← h, mo_conv _ _ _ measurableSet_Iic]
  constructor
  · rw [← mo_prod]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact show a + b ≤ 2*x by
      change a ≤ x at ha
      change b ≤ x at hb
      linarith
  · calc
      _ ≤ (μ.prod ν).real ((Iic x ×ˢ univ) ∪ (univ ×ˢ Iic x)) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ⟨a,b⟩ hab
        change a + b ≤ 2*x at hab
        by_cases ha : a ≤ x
        · exact Or.inl ⟨ha, mem_univ _⟩
        · exact Or.inr ⟨mem_univ _, show b ≤ x by linarith⟩
      _ ≤ _ := by
        simpa [mo_prod, measureReal_def] using
          (measureReal_union_le (μ := μ.prod ν) (Iic x ×ˢ univ) (univ ×ˢ Iic x))

private lemma mo_tail_sum (μ ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ μ = ρ) (s d : ℝ) :
    1 - cdf ρ (s+d) ≤ 2 * (1 - cdf μ s) + (1 - cdf μ d)^2 := by
  rw [← mo_tail, ← h, mo_conv _ _ _ measurableSet_Ioi]
  calc
    _ ≤ (μ.prod μ).real (((Ioi s ×ˢ univ) ∪ (univ ×ˢ Ioi s)) ∪ (Ioi d ×ˢ Ioi d)) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ⟨a,b⟩ hab
      change s+d < a+b at hab
      by_cases ha : s < a
      · exact Or.inl (Or.inl ⟨ha, mem_univ _⟩)
      by_cases hb : s < b
      · exact Or.inl (Or.inr ⟨mem_univ _, hb⟩)
      exact Or.inr ⟨show d < a by linarith, show d < b by linarith⟩
    _ ≤ _ := by
      refine (measureReal_union_le _ _).trans ?_
      have hh := measureReal_union_le (μ := μ.prod μ) (Ioi s ×ˢ univ) (univ ×ˢ Ioi s)
      simp only [mo_prod, mo_tail] at hh ⊢
      have hu : μ.real univ = 1 := by simp [measureReal_def]
      rw [hu] at hh
      linarith

private lemma mo_strict (μ ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ μ = ρ) (h0 : cdf μ 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) (hd : cdf μ (t/2) < cdf μ t) :
    cdf ρ t < (cdf μ t)^2 := by
  let B : Set (ℝ × ℝ) := Iic t ×ˢ Iic t
  let D : Set (ℝ × ℝ) := (Iic t \ Iic (t/2)) ×ˢ (Iic t \ Iic (t/2))
  let Z : Set (ℝ × ℝ) := (Iic 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0)
  have hz : (μ.prod μ).real Z ≤ 0 := by
    have hh := measureReal_union_le (μ := μ.prod μ) (Iic 0 ×ˢ univ) (univ ×ˢ Iic 0)
    simpa [Z, mo_prod, ← cdf_eq_real, h0] using hh
  have hdsub : D ⊆ B := fun _ h => ⟨h.1.1, h.2.1⟩
  have hDm : MeasurableSet D :=
    (measurableSet_Iic.diff measurableSet_Iic).prod (measurableSet_Iic.diff measurableSet_Iic)
  have hdpos : 0 < (μ.prod μ).real D := by
    dsimp [D]
    rw [mo_prod, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real]
    exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr hd)
  rw [cdf_eq_real, ← h, mo_conv _ _ _ measurableSet_Iic]
  calc
    _ ≤ (μ.prod μ).real ((B \ D) ∪ Z) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ⟨a,b⟩ hab
      change a+b ≤ t at hab
      by_cases ha : a ≤ 0
      · exact Or.inr (Or.inl ⟨ha, mem_univ _⟩)
      by_cases hb : b ≤ 0
      · exact Or.inr (Or.inr ⟨mem_univ _, hb⟩)
      refine Or.inl ⟨⟨show a ≤ t by linarith, show b ≤ t by linarith⟩, ?_⟩
      intro hh
      have ha' : ¬ a ≤ t/2 := hh.1.2
      have hb' : ¬ b ≤ t/2 := hh.2.2
      linarith
    _ ≤ (μ.prod μ).real (B \ D) + (μ.prod μ).real Z := measureReal_union_le _ _
    _ < _ := by
      rw [measureReal_sdiff hdsub hDm]
      have hB : (μ.prod μ).real B = (cdf μ t)^2 := by
        change (μ.prod μ).real (Iic t ×ˢ Iic t) = _
        rw [mo_prod, ← cdf_eq_real, pow_two]
      rw [hB]
      linarith

private lemma mo_tail_rpow (μ : Measure ℝ) (g k : ℝ) (hk : k < g)
    (hlt : ∀ t : ℝ, 0 ≤ t → cdf μ t < 1) :
    ∀ᶠ t : ℝ in atTop, k * (1 - cdf μ t) ≤ 1 - (cdf μ t)^g := by
  have hd : HasDerivAt (fun x : ℝ => x ^ g) g 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := g) (Or.inl one_ne_zero))
  have he : ∀ᶠ x : ℝ in nhdsWithin (1 : ℝ) {1}ᶜ, k < slope (fun x : ℝ => x ^ g) 1 x :=
    hd.tendsto_slope.eventually_const_lt hk
  have hm : Tendsto (cdf μ) atTop (nhdsWithin (1 : ℝ) {1}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_cdf_atTop μ, eventually_atTop.2 ⟨0, ?_⟩⟩
    intro t ht
    simpa using (ne_of_lt (hlt t ht))
  filter_upwards [hm.eventually he, eventually_ge_atTop (0 : ℝ)] with t hs ht
  have hp := sub_pos.mpr (hlt t ht)
  rw [slope_def_field, Real.one_rpow, ← neg_div_neg_eq] at hs
  have hh : k < (1 - (cdf μ t)^g) / (1 - cdf μ t) := by
    convert hs using 2 <;> ring
  exact le_of_lt ((lt_div_iff₀ hp).mp hh)

private lemma mo_decay_impossible (p : ℝ → ℝ) (a N c e : ℝ) (hN1 : 1 ≤ N)
    (hp : ∀ t ≥ 0, 0 < p t) (hm : Antitone p)
    (hlim : Tendsto p atTop (nhds 0)) (hc : 1 < c) (he : 0 < e)
    (hd : ∀ t ≥ a, p t ≤ N * p (2*t))
    (hs' : ∀ᶠ t : ℝ in atTop, ∀ s d : ℝ, t = s+d →
      (2*c+e)*p t ≤ 2*p s + (p d)^2) : False := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt N hc
  have hN : 0 < N := by linarith
  have hn0 : 0 < n := by
    by_contra! h
    have hn' : n = 0 := by omega
    subst n
    simp only [pow_zero] at hn
    linarith
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt (2*(n:ℝ)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hs'
  have hel : 0 < e / N^m := div_pos he (pow_pos hN _)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hlim.eventually_lt_const hel)
  let R : ℝ := max (max 1 a) (max A B)
  have hR : 1 ≤ R := (le_max_left 1 a).trans (le_max_left _ _)
  have hRa : a ≤ R := (le_max_right 1 a).trans (le_max_left _ _)
  have hRA : A ≤ R := (le_max_left A B).trans (le_max_right _ _)
  have hRB : B ≤ R := (le_max_right A B).trans (le_max_right _ _)
  have hR0 : 0 ≤ R := by linarith
  have hdy : ∀ j : ℕ, p R ≤ N^j * p (2^j * R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hscale : R ≤ (2:ℝ)^j * R := by
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hR0
      calc
        p R ≤ N^j * p (2^j * R) := ih
        _ ≤ N^j * (N * p (2 * (2^j * R))) :=
          mul_le_mul_of_nonneg_left (hd _ (hRa.trans hscale)) (by positivity)
        _ = N^(j+1) * p (2^(j+1) * R) := by
          rw [pow_succ, pow_succ]
          ring_nf
  have hnR : R ≤ (n:ℝ)*R := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
    simpa using mul_le_mul_of_nonneg_right hn1 hR0
  have h2n : (2*(n:ℝ))*R ≤ 2^m*R := mul_le_mul_of_nonneg_right hm'.le hR0
  have herr : (p R)^2 ≤ e * p ((2*(n:ℝ))*R) := by
    have hsmall := (lt_div_iff₀ (pow_pos hN m)).mp (hB R hRB)
    have hbound := (hdy m).trans
      (mul_le_mul_of_nonneg_left (hm h2n) (by positivity : 0 ≤ N^m))
    calc
      (p R)^2 ≤ p R * (N^m * p ((2*(n:ℝ))*R)) := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hbound (hp R hR0).le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsmall.le (hp _ (by positivity)).le
  have hiter : ∀ j : ℕ, j ≤ n → c^j * p (((n:ℝ)+j)*R) ≤ p ((n:ℝ)*R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      let s : ℝ := ((n:ℝ)+j)*R
      let t : ℝ := ((n:ℝ)+(j+1:ℕ))*R
      have ht : t = s + R := by dsimp [t,s]; push_cast; ring
      have hAt : A ≤ t := by
        refine hRA.trans (hnR.trans ?_)
        dsimp [t]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR0
      have ht2 : t ≤ (2*(n:ℝ))*R := by
        have hj' : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
        exact mul_le_mul_of_nonneg_right (by linarith) hR0
      have hh := hA t hAt s R ht
      have herror := herr.trans (mul_le_mul_of_nonneg_left (hm ht2) he.le)
      have hstep : c * p t ≤ p s := by nlinarith
      calc
        _ = c^j * (c*p t) := by rw [pow_succ, mul_assoc]
        _ ≤ c^j * p s := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ _ := ih (by omega)
  have hi := hiter n le_rfl
  rw [← two_mul] at hi
  have hdouble := hd ((n:ℝ)*R) (hRa.trans hnR)
  have hh : N * p ((2*(n:ℝ))*R) < c^n * p ((2*(n:ℝ))*R) :=
    mul_lt_mul_of_pos_right hn (hp _ (by positivity))
  rw [← mul_assoc] at hdouble
  linarith

private lemma mo_one_sub_pow (x : ℝ) (hx : 0 ≤ x) (h₁ : x ≤ 1) (n : ℕ) :
    1 - x^n ≤ (n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : x^n ≤ 1 := pow_le_one₀ hx h₁
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h₁)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157791.main) := by
  rintro ⟨μ, hprob, hzero, hrange, hpow, hclosed⟩
  let F : ℝ → ℝ := cdf (μ 1)
  have hF0 : ∀ t, 0 ≤ F t := cdf_nonneg (μ 1)
  have hF1 : ∀ t, 0 ≤ t → F t < 1 := by
    intro t ht
    have hm : F t ∈ Ico (0:ℝ) 1 := by
      rw [← hrange]
      exact ⟨t, ht, rfl⟩
    exact hm.2
  have hmono : Monotone F := monotone_cdf (μ 1)
  have hlim : Tendsto F atTop (nhds 1) := tendsto_cdf_atTop _
  obtain ⟨a, ha, hFa⟩ : ∃ a : ℝ, 0 ≤ a ∧ F a = 1/2 := by
    have hs : (1/2:ℝ) ∈ Ico (0:ℝ) 1 := by norm_num
    rw [← hrange] at hs
    exact hs
  have ha' : 0 < a := by
    by_contra! hh
    have hz : F a = 0 := hzero _ hh
    linarith
  have hFa' : 0 < F a := by rw [hFa]; norm_num
  have hF2a : 0 < F (2*a) := hFa'.trans_le (hmono (by linarith))
  have hF2a' : F (2*a) < 1 := hF1 _ (by positivity)
  let C := (2 * Real.log (F a)) / Real.log (F (2*a))
  have hbound : ∀ l g : ℝ, 0 < l → 0 < g → Measure.conv (μ l) (μ l) = μ g →
      g ≤ C*l := by
    intro l g hl hg hconv
    have instL : IsProbabilityMeasure (μ l) := hprob l hl
    have instG : IsProbabilityMeasure (μ g) := hprob g hg
    have hb := (mo_sum_bounds (μ l) (μ l) (μ g) hconv a).1
    rw [hpow l hl, hpow g hg] at hb
    change F a ^ l * F a ^ l ≤ F (2*a) ^ g at hb
    rw [← Real.rpow_add hFa', Real.rpow_def_of_pos hFa',
      Real.rpow_def_of_pos hF2a, Real.exp_le_exp] at hb
    have hlog := Real.log_neg hF2a hF2a'
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff_of_neg hlog]
    nlinarith only [hb]
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 C)
  have hMC : C ≤ (M:ℝ) := (le_max_right _ _).trans hM.le
  have hM1 : (1:ℝ) ≤ M := (le_max_left _ _).trans hM.le
  let N : ℕ := 2*M
  have hN1 : (1:ℝ) ≤ N := by dsimp [N]; push_cast; linarith
  let p : ℝ → ℝ := fun t => 1 - F t
  have hp : ∀ t ≥ 0, 0 < p t := fun t ht => sub_pos.mpr (hF1 t ht)
  have hpanti : Antitone p := fun s t hst => sub_le_sub_left (hmono hst) 1
  have hplim : Tendsto p atTop (nhds 0) := by
    simpa [p] using (tendsto_const_nhds (x := (1:ℝ))).sub hlim
  have hdouble : ∀ t ≥ a, p t ≤ (N:ℝ)*p (2*t) := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht
    have hFt : 0 < F t := hFa'.trans_le (hmono ht)
    have hFtt : 0 < F (2*t) := hFt.trans_le (hmono (by linarith))
    let l := Real.log (1/4) / Real.log (F t)
    have hl : 0 < l := div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num))
      (Real.log_neg hFt (hF1 t ht0))
    have hval : F t ^ l = 1/4 := by
      have heq : Real.log (F t) * l = Real.log (1/4) := by
        dsimp [l]
        field_simp [(Real.log_neg hFt (hF1 t ht0)).ne]
      rw [Real.rpow_def_of_pos hFt, heq, Real.exp_log (by norm_num)]
    obtain ⟨g, hg, hconv⟩ := hclosed l l hl hl
    have instL : IsProbabilityMeasure (μ l) := hprob l hl
    have instG : IsProbabilityMeasure (μ g) := hprob g hg
    have hb := (mo_sum_bounds (μ l) (μ l) (μ g) hconv t).2
    rw [hpow l hl, hpow g hg] at hb
    change F (2*t)^g ≤ F t^l + F t^l at hb
    rw [hval] at hb
    have hgm : g ≤ (M:ℝ)*l :=
      (hbound l g hl hg hconv).trans (mul_le_mul_of_nonneg_right hMC hl.le)
    have hh : F (2*t)^((M:ℝ)*l) ≤ 1/2 :=
      (Real.rpow_le_rpow_of_exponent_ge hFtt (cdf_le_one _ _) hgm).trans
        (by linarith only [hb])
    have hh2 : (F (2*t)^N)^l ≤ F t^l := by
      rw [hval, ← Real.rpow_natCast, ← Real.rpow_mul hFtt.le]
      have heq : (N:ℝ)*l = (M*l)+(M*l) := by dsimp [N]; push_cast; ring
      rw [heq, Real.rpow_add hFtt]
      nlinarith [Real.rpow_nonneg hFtt.le ((M:ℝ)*l)]
    have hh3 : F (2*t)^N ≤ F t :=
      (Real.rpow_le_rpow_iff (pow_nonneg hFtt.le _) hFt.le hl).mp hh2
    exact (sub_le_sub_left hh3 1).trans (mo_one_sub_pow _ hFtt.le (cdf_le_one _ _) N)
  have hstrict : ∃ t : ℝ, 0 ≤ t ∧ F (t/2) < F t := by
    by_contra! hh
    have hstep (s : ℝ) (hs : 0 ≤ s) : F (2*s) ≤ F s := by
      simpa using hh (2*s) (by positivity)
    have hiter : ∀ n : ℕ, F (2^n*a) ≤ F a := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_comm (2^n : ℝ) 2, mul_assoc]
        exact (hstep _ (by positivity)).trans ih
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_const_lt (by norm_num : (1/2:ℝ)<1))
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T/a) (by norm_num : (1:ℝ)<2)
    have hk' : T ≤ 2^k*a := ((div_lt_iff₀ ha').mp hk).le
    linarith [hT _ hk', hiter k]
  obtain ⟨g, hg, hconv⟩ := hclosed 1 1 one_pos one_pos
  have instOne : IsProbabilityMeasure (μ 1) := hprob 1 one_pos
  have instG : IsProbabilityMeasure (μ g) := hprob g hg
  have hg2 : 2 < g := by
    obtain ⟨t, ht, ht'⟩ := hstrict
    have hh := mo_strict (μ 1) (μ g) hconv (hzero 0 le_rfl) t ht ht'
    rw [hpow g hg, ← Real.rpow_two] at hh
    change F t ^ g < F t ^ (2:ℝ) at hh
    by_contra! hle
    exact hh.not_ge (Real.rpow_le_rpow_of_exponent_ge ((hF0 _).trans_lt ht') (hF1 t ht).le hle)
  let e : ℝ := (g-2)/4
  let c : ℝ := 1+e
  have he : 0 < e := by dsimp [e]; linarith
  have hc : 1 < c := by dsimp [c]; linarith
  have hk : 2*c+e < g := by dsimp [c,e]; linarith
  apply mo_decay_impossible p a (N:ℝ) c e hN1 hp hpanti hplim hc he hdouble
  filter_upwards [mo_tail_rpow (μ 1) g (2*c+e) hk hF1] with t ht s d htd
  have hh := mo_tail_sum (μ 1) (μ g) hconv s d
  rw [hpow g hg, ← htd] at hh
  exact ht.trans hh
