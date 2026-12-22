import OMAStatements.S_mo_307026

open Filter Topology
open OMA.S_mo_307026

namespace MO307026

abbrev E := ℂ × (ℂ × ℂ)
noncomputable def t (n : ℕ) : ℂ := (1 / 2) ^ n

lemma t_ne (n : ℕ) : t n ≠ 0 := pow_ne_zero _ (by norm_num)

lemma t_le (n : ℕ) : ‖t n‖ ≤ 1 := by
  rw [t, norm_pow, norm_div, norm_one]
  have h : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma t_lim : Tendsto t atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [norm_div, norm_one]
  norm_num

noncomputable def m (s : ℂ) (x y : E) : E :=
  (x.1 * y.1 / 3,
    (x.1 * y.2.1 + y.1 * x.2.1 + s * x.2.1 * y.2.1) / 3,
    (x.1 * y.2.2 + y.1 * x.2.2 + s * x.2.2 * y.2.2) / 3)

noncomputable def enc (s : ℂ) (x : E) : E :=
  (x.1 / 3, (x.1 + s * x.2.1) / 3, (x.1 + s * x.2.2) / 3)

noncomputable def dec (s : ℂ) (x : E) : E :=
  (3 * x.1, 3 * (x.2.1 - x.1) / s, 3 * (x.2.2 - x.1) / s)

lemma dec_enc {s : ℂ} (hs : s ≠ 0) (x : E) : dec s (enc s x) = x := by
  apply Prod.ext
  · dsimp [dec, enc]; ring
  · apply Prod.ext <;> dsimp [dec, enc] <;> field_simp <;> ring

lemma enc_dec {s : ℂ} (hs : s ≠ 0) (x : E) : enc s (dec s x) = x := by
  apply Prod.ext
  · dsimp [dec, enc]; ring
  · apply Prod.ext <;> dsimp [dec, enc] <;> field_simp <;> ring

lemma enc_mul (s : ℂ) (x y : E) : enc s (m s x y) = enc s x * enc s y := by
  apply Prod.ext
  · dsimp [enc, m]; ring
  · apply Prod.ext <;> dsimp [enc, m] <;> ring

lemma enc_add (s : ℂ) (x y : E) : enc s (x + y) = enc s x + enc s y := by
  apply Prod.ext
  · dsimp [enc]; ring
  · apply Prod.ext <;> dsimp [enc] <;> ring

lemma components (x : E) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2.1‖ ≤ ‖x‖ ∧ ‖x.2.2‖ ≤ ‖x‖ := by
  simp only [Prod.norm_def]
  exact ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..)⟩

lemma m_bound {s : ℂ} (hs : ‖s‖ ≤ 1) (x y : E) : ‖m s x y‖ ≤ ‖x‖ * ‖y‖ := by
  have bx := components x
  have by' := components y
  have b {a b c d : ℂ} (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖x‖)
      (hc : ‖c‖ ≤ ‖y‖) (hd : ‖d‖ ≤ ‖y‖) :
      ‖(a * d + c * b + s * b * d) / 3‖ ≤ ‖x‖ * ‖y‖ := by
    have h₁ := mul_le_mul ha hd (norm_nonneg _) (norm_nonneg x)
    have h₂ := mul_le_mul hb hc (norm_nonneg _) (norm_nonneg x)
    have h₃ : ‖s‖ * ‖b‖ ≤ ‖x‖ := by simpa using mul_le_mul hs hb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have h₄ := mul_le_mul h₃ hd (norm_nonneg _) (norm_nonneg x)
    have hn : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [norm_div, hn, div_le_iff₀ (by norm_num)]
    calc
      _ ≤ ‖a * d + c * b‖ + ‖s * b * d‖ := norm_add_le ..
      _ ≤ (‖a * d‖ + ‖c * b‖) + ‖s * b * d‖ := add_le_add (norm_add_le ..) le_rfl
      _ ≤ _ := by simp only [norm_mul]; linarith
  change max ‖x.1 * y.1 / 3‖ (max ‖_‖ ‖_‖) ≤ _
  refine max_le ?_ (max_le (b bx.1 bx.2.1 by'.1 by'.2.1) (b bx.1 bx.2.2 by'.1 by'.2.2))
  have h := mul_le_mul bx.1 by'.1 (norm_nonneg _) (norm_nonneg x)
  have hn : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [norm_div, norm_mul, hn, div_le_iff₀ (by norm_num)]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

lemma coc : cocompact ℕ = atTop := by
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

noncomputable def A := ZeroAtInftyContinuousMap ℕ E

noncomputable instance : NormedAddCommGroup A := inferInstanceAs (NormedAddCommGroup (ZeroAtInftyContinuousMap ℕ E))
noncomputable instance : NormedSpace ℂ A := inferInstanceAs (NormedSpace ℂ (ZeroAtInftyContinuousMap ℕ E))
instance : CompleteSpace A := inferInstanceAs (CompleteSpace (ZeroAtInftyContinuousMap ℕ E))

noncomputable abbrev val (x : A) : ℕ → E := (show ZeroAtInftyContinuousMap ℕ E from x)

lemma val_inj : Function.Injective val := fun _ _ h => ZeroAtInftyContinuousMap.ext (congrFun h)

lemma van (x : A) : Tendsto (val x) atTop (𝓝 0) := by
  rw [← coc]
  exact x.zero_at_infty'

noncomputable def make (f : ℕ → E) (h : Tendsto f atTop (𝓝 0)) : A where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := coc.symm ▸ h

@[simp] lemma val_make (f : ℕ → E) (h : Tendsto f atTop (𝓝 0)) (n : ℕ) : val (make f h) n = f n := rfl
@[simp] lemma val_add (x y : A) (n : ℕ) : val (x+y) n = val x n + val y n := rfl
@[simp] lemma val_sub (x y : A) (n : ℕ) : val (x-y) n = val x n - val y n := rfl
@[simp] lemma val_zero (n : ℕ) : val (0 : A) n = 0 := rfl
@[simp] lemma val_smul (c : ℂ) (x : A) (n : ℕ) : val (c • x) n = c • val x n := rfl

lemma eval_le (x : A) (n : ℕ) : ‖val x n‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (ZeroAtInftyContinuousMap.toBCF x) n

lemma norm_bound (x : A) {r : ℝ} (hr : 0 ≤ r) (h : ∀ n, ‖val x n‖ ≤ r) : ‖x‖ ≤ r :=
  (BoundedContinuousFunction.norm_le hr).2 h

noncomputable def times (x y : A) : A :=
  make (fun n => m (t n) (val x n) (val y n)) (by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (van x).norm.mul (van y).norm
    simp only [norm_zero, mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => m_bound (t_le n) _ _) h)

noncomputable instance : Mul A := ⟨times⟩
@[simp] lemma val_mul (x y : A) (n : ℕ) : val (x*y) n = m (t n) (val x n) (val y n) := rfl

noncomputable def emb : A → ℕ → E := fun x n => enc (t n) (val x n)

lemma emb_inj : Function.Injective emb := by
  intro x y h
  apply val_inj
  funext n
  simpa only [emb, dec_enc (t_ne n)] using congrArg (dec (t n)) (congrFun h n)

lemma emb_add (x y : A) : emb (x+y) = emb x + emb y := funext fun _n => enc_add _ _ _
lemma emb_mul (x y : A) : emb (x*y) = emb x * emb y := funext fun _n => enc_mul _ _ _
lemma emb_zero : emb (0 : A) = 0 := by funext n; simp [emb, enc]

noncomputable instance : NonUnitalRing A where
  __ := (inferInstance : AddCommGroup A)
  __ := (inferInstance : Mul A)
  mul_assoc x y z := emb_inj (by simp only [emb_mul, mul_assoc])
  left_distrib x y z := emb_inj (by simp only [emb_add, emb_mul, mul_add])
  right_distrib x y z := emb_inj (by simp only [emb_add, emb_mul, add_mul])
  zero_mul x := emb_inj (by simp only [emb_mul, emb_zero, zero_mul])
  mul_zero x := emb_inj (by simp only [emb_mul, emb_zero, mul_zero])

noncomputable instance : NonUnitalNormedRing A where
  __ := (inferInstance : NonUnitalRing A)
  __ := (inferInstance : NormedAddCommGroup A)
  norm_mul_le x y := norm_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n =>
    (m_bound (t_le n) _ _).trans (mul_le_mul (eval_le x n) (eval_le y n) (norm_nonneg _) (norm_nonneg _)))

instance : IsScalarTower ℂ A A := ⟨by
  intro c x y
  change (c • x) * y = c • (x * y)
  apply val_inj; funext n
  simp only [val_mul, val_smul]
  apply Prod.ext
  · dsimp [m]; ring
  · apply Prod.ext <;> dsimp [m] <;> ring⟩

instance : SMulCommClass ℂ A A := ⟨by
  intro c x y
  change c • (x * y) = x * (c • y)
  apply val_inj; funext n
  simp only [val_mul, val_smul]
  apply Prod.ext
  · dsimp [m]; ring
  · apply Prod.ext <;> dsimp [m] <;> ring⟩

lemma scalar_open : OpenMultiplication ℂ := by
  intro x y ε hε
  have aux (a b : ℂ) (ha : a ≠ 0) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z - a * b‖ < δ →
        ∃ v : ℂ, ‖v - b‖ < ε ∧ z = a * v := by
    refine ⟨ε * ‖a‖, mul_pos hε (norm_pos_iff.mpr ha), ?_⟩
    intro z hz
    refine ⟨z / a, ?_, ?_⟩
    · have he : z / a - b = (z - a * b) / a := by field_simp
      rw [he, norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha)]
      exact hz
    · field_simp
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst x; subst y
      let a : ℂ := (ε / 2 : ℝ)
      have han : ‖a‖ = ε / 2 := by simp [a, hε.le]
      have ha : a ≠ 0 := norm_pos_iff.mp (han ▸ (half_pos hε))
      obtain ⟨δ, hd, hh⟩ := aux a 0 ha
      refine ⟨δ, hd, fun z hz => ?_⟩
      obtain ⟨v, hv, he⟩ := hh z (by simpa using hz)
      exact ⟨a, v, by rw [sub_zero, han]; linarith, hv, he⟩
    · obtain ⟨δ, hd, hh⟩ := aux y x hy
      refine ⟨δ, hd, fun z hz => ?_⟩
      obtain ⟨u, hu, he⟩ := hh z (by rwa [mul_comm y x])
      exact ⟨u, y, hu, by simpa using hε, he.trans (mul_comm _ _)⟩
  · obtain ⟨δ, hd, hh⟩ := aux x y hx
    refine ⟨δ, hd, fun z hz => ?_⟩
    obtain ⟨v, hv, he⟩ := hh z hz
    exact ⟨x, v, by simpa using hε, hv, he⟩

lemma prod_open {B C : Type*} [NonUnitalNormedRing B] [NonUnitalNormedRing C]
    (hB : OpenMultiplication B) (hC : OpenMultiplication C) : OpenMultiplication (B × C) := by
  intro x y ε hε
  obtain ⟨r, hr, h₁⟩ := hB x.1 y.1 ε hε
  obtain ⟨s, hs, h₂⟩ := hC x.2 y.2 ε hε
  refine ⟨min r s, lt_min hr hs, fun z hz => ?_⟩
  rw [Prod.norm_def, max_lt_iff] at hz
  obtain ⟨u, v, hu, hv, he⟩ := h₁ z.1 (hz.1.trans_le (min_le_left _ _))
  obtain ⟨u', v', hu', hv', he'⟩ := h₂ z.2 (hz.2.trans_le (min_le_right _ _))
  exact ⟨(u,u'), (v,v'), max_lt hu hu', max_lt hv hv', Prod.ext he he'⟩

lemma factor (s : ℂ) (w : E) : ∃ u v : E, ‖u‖ ≤ Real.sqrt (3 * ‖w‖) ∧
    ‖v‖ ≤ Real.sqrt (3 * ‖w‖) ∧ w = m s u v := by
  by_cases hw : w = 0
  · subst w; exact ⟨0, 0, by simp, by simp, by apply Prod.ext <;> simp [m] <;> rfl⟩
  let r := Real.sqrt (3 * ‖w‖)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by norm_num) (norm_pos_iff.2 hw))
  have hr2 : r ^ 2 = 3 * ‖w‖ := Real.sq_sqrt (by positivity)
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨((r : ℂ),0,0), ((3 : ℂ) / (r : ℂ)) • w, ?_, ?_, ?_⟩
  · change ‖((r : ℂ),0,0)‖ ≤ r
    simp only [Prod.norm_def, norm_zero, max_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, max_eq_left hr.le, le_refl]
  · have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [norm_smul, norm_div, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith
  · apply Prod.ext
    · dsimp [m]; field_simp
    · apply Prod.ext <;> dsimp [m] <;> field_simp <;> ring

lemma coord_open (s : ℂ) (hs : s ≠ 0) (x y : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : E, ‖z - m s x y‖ < δ →
      ∃ u v : E, ‖u-x‖ < ε ∧ ‖v-y‖ < ε ∧ z = m s u v := by
  have hd : Continuous (dec s) := by unfold dec; fun_prop
  have he : Continuous (enc s) := by unfold enc; fun_prop
  obtain ⟨a, ha, hxa⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := enc s x)) ε hε
  obtain ⟨b, hb, hyb⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := enc s y)) ε hε
  obtain ⟨c, hc, hxy⟩ := (prod_open scalar_open (prod_open scalar_open scalar_open))
    (enc s x) (enc s y) (min a b) (lt_min ha hb)
  obtain ⟨δ, hδ, hzδ⟩ := Metric.continuousAt_iff.mp (he.continuousAt (x := m s x y)) c hc
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨u,v,hu,hv,hm⟩ := hxy (enc s z) (by
    rw [← enc_mul, ← dist_eq_norm]
    exact hzδ (by rwa [dist_eq_norm]))
  refine ⟨dec s u, dec s v, ?_, ?_, ?_⟩
  · have H := hxa (x := u) (by rw [dist_eq_norm]; exact hu.trans_le (min_le_left _ _))
    simpa only [dist_eq_norm, dec_enc hs] using H
  · have H := hyb (x := v) (by rw [dist_eq_norm]; exact hv.trans_le (min_le_right _ _))
    simpa only [dist_eq_norm, dec_enc hs] using H
  · have H := congrArg (dec s) hm
    rw [dec_enc hs] at H
    rw [← dec_enc hs (m s (dec s u) (dec s v)), enc_mul, enc_dec hs, enc_dec hs]
    exact H

lemma finite_radius (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (N : ℕ) :
    ∃ d > 0, ∀ n < N, d ≤ f n := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ N ih =>
    obtain ⟨d, hd, H⟩ := ih
    refine ⟨min d (f N), lt_min hd (hf N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
    · exact (min_le_left ..).trans (H n h)
    · exact min_le_right ..

lemma openA : OpenMultiplication A := by
  classical
  intro x y ε hε
  let η := min (ε / 4) (ε ^ 2 / 100)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η ≤ ε / 4 := min_le_left ..
  have hη₂ : η ≤ ε ^ 2 / 100 := min_le_right ..
  have hη₃ : η * η ≤ (ε / 4) * (ε / 4) := mul_le_mul hη₁ hη₁ hη.le (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((van x).norm.eventually_lt_const (by simpa using hη)).and
    ((van y).norm.eventually_lt_const (by simpa using hη)))
  choose rad hrad H using fun n => coord_open (t n) (t_ne n) (val x n) (val y n) (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hsmall⟩ := finite_radius rad hrad N
  refine ⟨min d η, lt_min hd hη, fun z hz => ?_⟩
  have hloc (n : ℕ) : ‖val z n - m (t n) (val x n) (val y n)‖ < min d η := by
    simpa only [val_sub, val_mul] using (eval_le (z - x*y) n).trans_lt hz
  have hchoose (n : ℕ) : ∃ u v : E, val z n = m (t n) u v ∧
      ‖u-val x n‖ ≤ 3*ε/4 ∧ ‖v-val y n‖ ≤ 3*ε/4 ∧
      (N ≤ n → ‖u‖ ≤ Real.sqrt (3 * ‖val z n‖) ∧ ‖v‖ ≤ Real.sqrt (3 * ‖val z n‖)) := by
    by_cases hn : n < N
    · obtain ⟨u,v,hu,hv,hm⟩ := H n (val z n) ((hloc n).trans_le ((min_le_left ..).trans (hsmall n hn)))
      exact ⟨u,v,hm, by linarith, by linarith, fun h => (not_le_of_gt hn h).elim⟩
    · have hn' := Nat.le_of_not_gt hn
      have hx : ‖val x n‖ ≤ η := (hN n hn').1.le
      have hy : ‖val y n‖ ≤ η := (hN n hn').2.le
      have hzn : ‖val z n‖ ≤ η + η * η := by
        calc
          _ ≤ ‖val z n - m (t n) (val x n) (val y n)‖ + ‖m (t n) (val x n) (val y n)‖ := norm_le_norm_sub_add ..
          _ ≤ _ := add_le_add ((hloc n).le.trans (min_le_right ..))
            ((m_bound (t_le n) _ _).trans (mul_le_mul hx hy (norm_nonneg _) hη.le))
      have hroot : Real.sqrt (3 * ‖val z n‖) ≤ ε/2 := by
        apply (Real.sqrt_le_iff).2
        constructor
        · positivity
        · nlinarith
      obtain ⟨u,v,hu,hv,hm⟩ := factor (t n) (val z n)
      exact ⟨u,v,hm,(norm_sub_le ..).trans (by linarith [hu.trans hroot]),
        (norm_sub_le ..).trans (by linarith [hv.trans hroot]), fun _ => ⟨hu,hv⟩⟩
  choose u v hm hu hv htail using hchoose
  have hroot : Tendsto (fun n => Real.sqrt (3 * ‖val z n‖)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (3 : ℝ)) |>.mul (van z).norm |>.sqrt
    simpa only [norm_zero, mul_zero, Real.sqrt_zero] using h
  have vanish (f : ℕ → E) (hf : ∀ n ≥ N, ‖f n‖ ≤ Real.sqrt (3 * ‖val z n‖)) : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_atTop.2 ⟨N,hf⟩) hroot
  let a := make u (vanish u fun n h => (htail n h).1)
  let b := make v (vanish v fun n h => (htail n h).2)
  refine ⟨a,b,?_,?_,?_⟩
  · exact (norm_bound _ (by positivity) (fun n => hu n)).trans_lt (by linarith)
  · exact (norm_bound _ (by positivity) (fun n => hv n)).trans_lt (by linarith)
  · exact val_inj (funext hm)

lemma escapes {ι : Type*} (U : Ultrafilter ι) (hU : ¬ CountableInterFilter (U : Filter ι)) :
    ∃ n : ι → ℕ, Tendsto n (U : Filter ι) atTop := by
  classical
  have hs : ∃ S : Set (Set ι), S.Countable ∧ (∀ s ∈ S, s ∈ (U : Filter ι)) ∧ ⋂₀ S ∉ (U : Filter ι) := by
    by_contra! H
    exact hU ⟨fun S hS hmem => H S hS hmem⟩
  obtain ⟨S, hS, hmem, hinter⟩ := hs
  obtain ⟨f, hf⟩ := hS.exists_eq_range (show S.Nonempty from by
    by_contra! H
    apply hinter
    simp [H])
  subst S
  have hlarge : ∀ᶠ i in (U : Filter ι), ∃ k, i ∉ f k := by
    have hc := (Ultrafilter.compl_mem_iff_notMem (f := U)).2 hinter
    filter_upwards [hc] with i hi
    simpa [Set.sInter_range] using hi
  let n (i : ι) := if h : ∃ k, i ∉ f k then Nat.find h else 0
  refine ⟨n, tendsto_atTop.2 (fun k => ?_)⟩
  have hsmall : ∀ᶠ i in (U : Filter ι), ∀ j ∈ Finset.range k, i ∈ f j := by
    exact (eventually_all_finset (Finset.range k)).2 (fun j _ => hmem _ ⟨j, rfl⟩)
  filter_upwards [hlarge, hsmall] with i hi hj
  dsimp only [n]
  rw [dif_pos hi]
  by_contra! hk
  exact Nat.find_spec hi (hj _ (Finset.mem_range.mpr hk))

lemma compact_lim {ι B : Type*} [SeminormedAddCommGroup B] [ProperSpace B]
    (U : Ultrafilter ι) (f : ι → B) {M : ℝ} (hM : ∀ i, ‖f i‖ ≤ M) :
    ∃ b, Tendsto f (U : Filter ι) (𝓝 b) := by
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall (0 : B) M).ultrafilter_le_nhds' (U.map f)
    (by change ∀ᶠ i in (U : Filter ι), f i ∈ Metric.closedBall 0 M
        exact Eventually.of_forall (fun i => by simpa [Metric.mem_closedBall, dist_zero_right] using hM i))
  exact ⟨b, hb⟩

noncomputable def family {ι B : Type*} [SeminormedAddCommGroup B] (f : ι → B) (M : ℝ)
    (hM : ∀ i, ‖f i‖ ≤ M) : BoundedFamily ι B := by
  letI : TopologicalSpace ι := ⊥
  exact { toFun := f
          continuous_toFun := continuous_bot
          map_bounded' := ⟨M + M, fun i j => (dist_le_norm_add_norm _ _).trans (add_le_add (hM i) (hM j))⟩ }

lemma bound_family {ι B : Type*} [SeminormedAddCommGroup B] (f : BoundedFamily ι B) :
    ∃ M : ℝ, ∀ j, ‖f j‖ ≤ M := by
  let : TopologicalSpace ι := ⊥
  exact ⟨‖f‖, fun j => BoundedContinuousFunction.norm_coe_le_norm f j⟩

noncomputable def spike (n : ℕ) (x : E) : A :=
  make (fun k => if k = n then x else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    rw [if_neg (by omega)])

@[simp] lemma spike_at (n : ℕ) (x : E) : val (spike n x) n = x := by simp [spike]

lemma spike_le (n : ℕ) (x : E) : ‖spike n x‖ ≤ ‖x‖ := by
  apply norm_bound _ (norm_nonneg _)
  intro k
  simp only [spike, val_make]
  split <;> simp

noncomputable def e₁ : E := (0, 1, 0)
noncomputable def e₂ : E := (0, 0, 1)
noncomputable def zz (r : ℝ) : E := (0, (r : ℂ), (r : ℂ))

lemma spike_mul_zero (n : ℕ) : spike n e₁ * spike n e₂ = 0 := by
  apply val_inj
  funext k
  by_cases h : k = n <;> simp [spike, h, m, e₁, e₂]

lemma obstruction (r : ℝ) (hr : r ≠ 0) (u v : E)
    (hu : ‖u-e₁‖ ≤ (1/4 : ℝ)) (hv : ‖v-e₂‖ ≤ (1/4 : ℝ)) : m 0 u v ≠ zz r := by
  intro h
  have h₀ : u.1 * v.1 = 0 := by
    have H := congrArg Prod.fst h
    change u.1 * v.1 / 3 = 0 at H
    exact (div_eq_zero_iff.mp H).resolve_right (by norm_num)
  have h₁ : u.1 * v.2.1 + v.1 * u.2.1 = 3 * (r : ℂ) := by
    have H := congrArg (fun x : E => x.2.1) h
    simp only [m, zz, zero_mul, add_zero] at H
    linear_combination 3 * H
  have h₂ : u.1 * v.2.2 + v.1 * u.2.2 = 3 * (r : ℂ) := by
    have H := congrArg (fun x : E => x.2.2) h
    simp only [m, zz, zero_mul, add_zero] at H
    linear_combination 3 * H
  have hu₁ : ‖u.2.1 - 1‖ ≤ (1/4 : ℝ) := (components (u-e₁)).2.1.trans hu
  have hu₂ : ‖u.2.2 - 0‖ ≤ (1/4 : ℝ) := (components (u-e₁)).2.2.trans hu
  have hv₁ : ‖v.2.1 - 0‖ ≤ (1/4 : ℝ) := (components (v-e₂)).2.1.trans hv
  have hv₂ : ‖v.2.2 - 1‖ ≤ (1/4 : ℝ) := (components (v-e₂)).2.2.trans hv
  have ne_comp (b c : ℂ) (hb : ‖b-1‖ ≤ (1/4 : ℝ)) (hc : ‖c-0‖ ≤ (1/4 : ℝ)) : b ≠ c := by
    intro he
    subst c
    have hh := norm_le_norm_sub_add (1 : ℂ) b
    rw [norm_one, norm_sub_rev] at hh
    rw [sub_zero] at hc
    linarith
  have un := ne_comp _ _ hu₁ hu₂
  have vn := (ne_comp _ _ hv₂ hv₁).symm
  have rr : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hprod : (3 : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) rr
  rcases mul_eq_zero.mp h₀ with h0 | h0
  · simp only [h0, zero_mul, zero_add] at h₁ h₂
    have H : v.1 * u.2.1 = v.1 * u.2.2 := h₁.trans h₂.symm
    by_cases hv0 : v.1 = 0
    · exact hprod (by simpa [hv0] using h₁.symm)
    · exact un (mul_left_cancel₀ hv0 H)
  · simp only [h0, zero_mul, add_zero] at h₁ h₂
    have H : u.1 * v.2.1 = u.1 * v.2.2 := h₁.trans h₂.symm
    by_cases hu0 : u.1 = 0
    · exact hprod (by simpa [hu0] using h₁.symm)
    · exact vn (mul_left_cancel₀ hu0 H)

universe w

instance : SMulCommClass ℂ (ULift.{w} A) (ULift.{w} A) := ⟨fun a b c =>
  congrArg ULift.up (smul_comm a b.down c.down)⟩

lemma lift_open : OpenMultiplication (ULift.{w} A) := by
  intro x y ε hε
  obtain ⟨δ,hδ,H⟩ := openA x.down y.down ε hε
  refine ⟨δ,hδ,fun z hz => ?_⟩
  obtain ⟨u,v,hu,hv,he⟩ := H z.down hz
  exact ⟨ULift.up u, ULift.up v, hu, hv, congrArg ULift.up he⟩

set_option maxHeartbeats 2000000 in
lemma bad {ι : Type*} (U : Ultrafilter ι) (hU : ¬ CountableInterFilter (U : Filter ι)) :
    ¬ UltrapowerOpenMultiplication (A := ULift.{w} A) U := by
  intro hop
  obtain ⟨n, hn⟩ := escapes U hU
  let x := family (fun i => (ULift.up (spike (n i) e₁) : ULift.{w} A)) ‖e₁‖ (fun i => spike_le ..)
  let y := family (fun i => (ULift.up (spike (n i) e₂) : ULift.{w} A)) ‖e₂‖ (fun i => spike_le ..)
  obtain ⟨δ, hδ, H⟩ := hop x y (1/4) (by norm_num)
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  let z := family (fun i => (ULift.up (spike (n i) (zz r)) : ULift.{w} A)) ‖zz r‖ (fun i => spike_le ..)
  have hzr : ‖zz r‖ = r := by
    simp only [zz, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      max_self, max_eq_right hr.le]
  have hx (i : ι) : val (x i).down (n i) = e₁ := spike_at ..
  have hy (i : ι) : val (y i).down (n i) = e₂ := spike_at ..
  have hz (i : ι) : val (z i).down (n i) = zz r := spike_at ..
  have zbound (i : ι) : ‖z i - x i * y i‖ ≤ r := by
    change ‖spike (n i) (zz r) - spike (n i) e₁ * spike (n i) e₂‖ ≤ r
    rw [spike_mul_zero, sub_zero]
    exact (spike_le (n i) (zz r)).trans_eq hzr
  have limnorm (f : ι → ULift.{w} A) (h : ∃ M : ℝ, ∀ i, ‖f i‖ ≤ M) :
      Tendsto (fun i => ‖f i‖) (U : Filter ι) (𝓝 (limUnder (U : Filter ι) fun i => ‖f i‖)) := by
    obtain ⟨M,hM⟩ := h
    exact tendsto_nhds_limUnder (compact_lim U _ (fun i => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f i))] using hM i))
  have hzlim := limnorm (fun i => z i - x i * y i) ⟨r,zbound⟩
  obtain ⟨u,v,hu,hv,he⟩ := H z ((le_of_tendsto hzlim (Eventually.of_forall zbound)).trans_lt (by dsimp [r]; linarith))
  obtain ⟨Mu,hMu⟩ := bound_family u
  obtain ⟨Mv,hMv⟩ := bound_family v
  have zle (i : ι) : ‖z i‖ ≤ ‖zz r‖ := spike_le ..
  obtain ⟨p,hp⟩ := compact_lim U (fun i => val (u i).down (n i)) (fun i => (eval_le _ _).trans (hMu i))
  obtain ⟨q,hq⟩ := compact_lim U (fun i => val (v i).down (n i)) (fun i => (eval_le _ _).trans (hMv i))
  have diff (f g : BoundedFamily ι (ULift.{w} A)) {p a : E}
      (hf : Tendsto (fun i => val (f i).down (n i)) (U : Filter ι) (𝓝 p))
      (hg : ∀ i, val (g i).down (n i) = a) (h : limUnder (U : Filter ι) (fun i => ‖f i - g i‖) < 1/4) :
      ‖p-a‖ ≤ 1/4 := by
    obtain ⟨M,hM⟩ := bound_family f
    obtain ⟨N,hN⟩ := bound_family g
    have hh := limnorm (fun i => f i - g i) ⟨M+N, fun i => (norm_sub_le ..).trans (add_le_add (hM i) (hN i))⟩
    refine (le_of_tendsto_of_tendsto (hf.sub tendsto_const_nhds).norm hh (Eventually.of_forall fun i => ?_)).trans h.le
    change ‖val (f i).down (n i) - a‖ ≤ ‖(f i).down - (g i).down‖
    simpa only [val_sub, hg] using eval_le ((f i).down - (g i).down) (n i)
  have pu := diff u x hp hx hu
  have qv := diff v y hq hy hv
  have hm : Continuous (fun a : ℂ × (E × E) => m a.1 a.2.1 a.2.2) := by unfold m; fun_prop
  have hml : Tendsto (fun i => m (t (n i)) (val (u i).down (n i)) (val (v i).down (n i)))
      (U : Filter ι) (𝓝 (m 0 p q)) :=
    hm.continuousAt.tendsto.comp ((t_lim.comp hn).prodMk_nhds (hp.prodMk_nhds hq))
  have hres := limnorm (fun i => z i - u i * v i) ⟨‖zz r‖ + Mu * Mv, fun i =>
    (norm_sub_le ..).trans (add_le_add (zle i) ((norm_mul_le ..).trans
      (mul_le_mul (hMu i) (hMv i) (norm_nonneg _) ((norm_nonneg _).trans (hMu i)))))⟩
  have hres0 : Tendsto (fun i => ‖z i - u i * v i‖) (U : Filter ι) (𝓝 0) := he ▸ hres
  have h0 : ‖zz r - m 0 p q‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hml).norm hres0 (Eventually.of_forall fun i => ?_)
    change ‖zz r - m (t (n i)) (val (u i).down (n i)) (val (v i).down (n i))‖ ≤
      ‖(z i).down - (u i).down * (v i).down‖
    simpa only [val_sub, val_mul, hz] using eval_le ((z i).down - (u i).down * (v i).down) (n i)
  exact obstruction r hr.ne' p q pu qv (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm

end MO307026

theorem OMA.solution : type_of% @OMA.S_mo_307026.main := by
  intro h
  obtain ⟨ι,U,hU,hm⟩ := h (ULift MO307026.A) MO307026.lift_open
  exact MO307026.bad U hU hm