import OMAStatements.S_mo_509579
open OMA.S_mo_509579
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

open scoped MeasureTheory

lemma mo509579_interval (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ENNReal.ofReal (Real.exp (-1) * (b - a)) ≤ expMeasure 1 (Set.Icc a b) := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Icc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← Real.volume_Icc, ← setLIntegral_const]
  apply setLIntegral_mono
  · unfold gammaPDF gammaPDFReal
    simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  · intro x hx
    unfold gammaPDF gammaPDFReal
    rw [if_pos (ha.trans hx.1)]
    simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
      one_mul, Real.exp_le_exp, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
    linarith [hx.2]

lemma mo509579_prefix (d ε a q : ℝ) (k n : ℕ) (hd : 0 ≤ d)
    (he : 2 * d < ε) (hd1 : 2 * d ≤ 1) (hn : k + 1 ≤ n)
    (ha : a < (k : ℝ)) (hq : 0 ≤ q) (hqd : q ≤ Real.exp (-1) * d) :
    ENNReal.ofReal (q * q) ^ (k + 1) ≤ tailProbability n ε a := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let s := Finset.range (k + 1)
  let A : Set (ℝ × ℝ) := Set.Icc d (2 * d) ×ˢ Set.Icc 0 d
  let C : Set (ℕ → ℝ × ℝ) := (↑s : Set ℕ).pi (fun _ => A)
  have hsub : C ⊆ {x | ∃ l : ℕ, a < (prefixCount x n ε l : ℝ)} := by
    intro x hx
    have hx' (i : ℕ) (hi : i < k + 1) :
        (x i).1 ∈ Set.Icc d (2 * d) ∧ (x i).2 ∈ Set.Icc 0 d :=
      hx i (by simpa [s] using hi)
    refine ⟨k + 1, ha.trans_le ?_⟩
    have hcard : k ≤ prefixCount x n ε (k + 1) := by
      unfold prefixCount
      have hsubset : s.erase 0 ⊆ s.filter (fun i => birthTime x i ≤ n ∧
          ∃ j : ℕ, j < i ∧ birthTime x i - ε < birthTime x j + (x j).2 ∧
            birthTime x j + (x j).2 ≤ birthTime x i) := by
        intro i hi
        obtain ⟨hi0, his⟩ := Finset.mem_erase.mp hi
        have hik : i < k + 1 := Finset.mem_range.mp his
        refine Finset.mem_filter.mpr ⟨his, ?_, ?_⟩
        · calc
            birthTime x i ≤ ∑ j ∈ Finset.range (i + 1), (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              exact (hx' j (by have := Finset.mem_range.mp hj; omega)).1.2.trans hd1
            _ = (i : ℝ) + 1 := by simp
            _ ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          have hg := (hx' (j + 1) hik).1
          have hl := (hx' j (by omega)).2
          have hb : birthTime x (j + 1) = birthTime x j + (x (j + 1)).1 :=
            Finset.sum_range_succ _ _
          exact ⟨j, by omega, by rw [hb]; linarith [hg.2, hl.1],
            by rw [hb]; linarith [hg.1, hl.2]⟩
      have hc := Finset.card_le_card hsubset
      rw [Finset.card_erase_of_mem (by simp [s] : 0 ∈ s)] at hc
      simpa [s] using hc
    exact_mod_cast hcard
  refine le_trans ?_ (measure_mono hsub)
  have hC : streamLaw C = ((expMeasure 1).prod (expMeasure 1) A) ^ (k + 1) := by
    unfold streamLaw
    change (Measure.infinitePi (fun _ : ℕ => (expMeasure 1).prod (expMeasure 1)))
      ((↑s : Set ℕ).pi (fun _ => A)) = _
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)]
    simp only [Finset.prod_const, s, Finset.card_range, A]
  rw [hC, ENNReal.ofReal_mul hq]
  apply pow_le_pow_left'
  change _ ≤ ((expMeasure 1).prod (expMeasure 1)) (Set.Icc d (2 * d) ×ˢ Set.Icc 0 d)
  rw [Measure.prod_prod]
  have hgap := mo509579_interval d (2 * d) hd hd1
  have hlen : 2 * d - d = d := by ring
  rw [hlen] at hgap
  have hlife := mo509579_interval 0 d le_rfl (by linarith)
  rw [sub_zero] at hlife
  exact mul_le_mul' ((ENNReal.ofReal_le_ofReal hqd).trans hgap)
    ((ENNReal.ofReal_le_ofReal hqd).trans hlife)

lemma mo509579_bound (m : ℕ) (hm : 2 ≤ m) :
    ((-16 : ℝ) : EReal) ≤ limsup (fun n : ℕ =>
      ENNReal.log (tailProbability n (Real.exp (-2 * (m : ℝ)))
        ((n : ℝ) / Real.log (1 / Real.exp (-2 * (m : ℝ))))) / (n : EReal)) atTop := by
  refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
  apply frequently_atTop.2
  intro N
  let k := N + 1
  let n := m * k
  let ε := Real.exp (-2 * (m : ℝ))
  let d := Real.exp (-3 * (m : ℝ))
  let q := Real.exp (-4 * (m : ℝ))
  have hk : 1 ≤ k := by omega
  have hn : k + 1 ≤ n := by
    have := Nat.mul_le_mul_right k hm
    dsimp [n]
    omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 2 * d < ε := by
    have hx : (2 : ℝ) < Real.exp (m : ℝ) := by
      linarith [Real.add_one_le_exp (m : ℝ)]
    calc
      2 * d < Real.exp (m : ℝ) * d := mul_lt_mul_of_pos_right hx (Real.exp_pos _)
      _ = ε := by dsimp [d, ε]; rw [← Real.exp_add]; congr 1; ring
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith
  have hq : q ≤ Real.exp (-1) * d := by
    dsimp [q, d]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hlogε : Real.log (1 / ε) = 2 * (m : ℝ) := by
    simp [ε]
  have ha : (n : ℝ) / Real.log (1 / ε) < (k : ℝ) := by
    rw [hlogε, div_lt_iff₀ (by linarith : 0 < 2 * (m : ℝ))]
    push_cast [n]
    nlinarith
  have hp := mo509579_prefix d ε ((n : ℝ) / Real.log (1 / ε)) q k n
    (Real.exp_pos _).le he (he.le.trans hε1) hn ha (Real.exp_pos _).le hq
  have hqq : q * q = Real.exp (-8 * (m : ℝ)) := by
    dsimp [q]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hqq] at hp
  have hlog := ENNReal.log_monotone hp
  rw [ENNReal.log_pow, ENNReal.log_ofReal, if_neg (not_le_of_gt (Real.exp_pos _)),
    Real.log_exp] at hlog
  refine ⟨n, by dsimp [k] at hn; omega, ?_⟩
  change ((-16 : ℝ) : EReal) ≤ ENNReal.log (tailProbability n ε
    ((n : ℝ) / Real.log (1 / ε))) / (n : EReal)
  have hn0 : 0 < n := by omega
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast hn0)
    (by rw [← EReal.coe_natCast]; exact EReal.coe_ne_top _)]
  refine le_trans ?_ hlog
  rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul]
  apply EReal.coe_le_coe_iff.mpr
  push_cast [n]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ))
    (by linarith : 0 ≤ (k : ℝ) - 1)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509579.main) := by
  intro h
  let e (m : ℕ) := Real.exp (-2 * (m : ℝ))
  have he : Tendsto e atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · apply Real.tendsto_exp_atBot.comp
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by norm_num)
    · exact Eventually.of_forall (fun m => Real.exp_pos _)
  have hf : ∃ᶠ m : ℕ in atTop, 2 ≤ m := (eventually_ge_atTop 2).frequently
  let f (ε : ℝ) := limsup (fun n : ℕ =>
    ENNReal.log (tailProbability n ε ((n : ℝ) / Real.log (1 / ε))) / (n : EReal)) atTop
  have hh : ∃ᶠ m : ℕ in atTop, ((-16 : ℝ) : EReal) ≤ f (e m) :=
    hf.mono (fun m hm => mo509579_bound m hm)
  have hbound : ((-16 : ℝ) : EReal) ≤ limsup f (𝓝[>] (0 : ℝ)) :=
    le_limsup_of_frequently_le (he.frequently hh)
      ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
  change limsup f (𝓝[>] (0 : ℝ)) = ⊥ at h
  rw [h] at hbound
  exact (not_le_of_gt (EReal.bot_lt_coe _)) hbound
