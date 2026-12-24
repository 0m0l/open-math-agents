import OMAStatements.S_mo_306747

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace OMA.S_mo_306747

private theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

private theorem avg_mul {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    average (fun a => c * f a) = c * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

private theorem peak_le {n : ℕ} {s : Finset (Vec n)} {b : Bool} {w : Vec n} {B : ℝ}
    (h : ∀ v ∈ s, (if b then |dot v w| else dot v w) ≤ B) (hB : 0 ≤ B) :
    peak s b w ≤ B := by
  classical
  unfold peak
  apply Finset.sup'_le
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · cases b <;> simpa [dot] using hB
  · exact h v hv

private theorem le_peak {n : ℕ} {s : Finset (Vec n)} {b : Bool} {w v : Vec n}
    (h : v = 0 ∨ v ∈ s) : (if b then |dot v w| else dot v w) ≤ peak s b w := by
  classical
  unfold peak
  exact Finset.le_sup' (fun v : Vec n => if b then |dot v w| else dot v w)
    (Finset.mem_insert.mpr h)

private theorem peak_nonneg {n : ℕ} (s : Finset (Vec n)) (b : Bool) (w : Vec n) :
    0 ≤ peak s b w := by
  have h := le_peak (s := s) (b := b) (w := w) (v := 0) (Or.inl rfl)
  cases b <;> simpa [dot] using h

private theorem continuous_peak {n : ℕ} (s : Finset (Vec n)) (b : Bool) :
    Continuous (peak s b) := by
  classical
  unfold peak
  refine Continuous.finset_sup'_apply _ fun v _ => ?_
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, dot] <;> fun_prop

private theorem dot_mix {n : ℕ} (v u w : Vec n) (a b : ℝ) :
    dot v (a • u + b • w) = a * dot v u + b * dot v w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem peak_mix {n : ℕ} (s : Finset (Vec n)) (u w : Vec n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    peak s true (a • u + b • w) ≤ a * peak s true u + b * peak s true w := by
  refine peak_le ?_ (add_nonneg (mul_nonneg ha (peak_nonneg ..))
    (mul_nonneg hb (peak_nonneg ..)))
  intro v hv
  simp only [↓reduceIte, dot_mix]
  calc
    _ ≤ |a * dot v u| + |b * dot v w| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (by simpa using (le_peak (s := s) (b := true) (w := u) (Or.inr hv))) ha)
        (mul_le_mul_of_nonneg_left
        (by simpa using (le_peak (s := s) (b := true) (w := w) (Or.inr hv))) hb)

private noncomputable def signed {n : ℕ} (b : Fin n → Bool) (u : Vec n) : Vec n :=
  fun i => sign (b i) * u i

private noncomputable def weighted {n : ℕ} (s : Finset (Vec n)) (u : Vec n) : ℝ :=
  average fun b => peak s true (signed b u)

private theorem weighted_nonneg {n : ℕ} (s : Finset (Vec n)) (u : Vec n) :
    0 ≤ weighted s u :=
  div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg ..) (by positivity)

private theorem weighted_mix {n : ℕ} (s : Finset (Vec n)) (x y : Vec n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weighted s (a • x + b • y) ≤ a * weighted s x + b * weighted s y := by
  unfold weighted
  have h (u : Fin n → Bool) : signed u (a • x + b • y) =
      a • signed u x + b • signed u y := by
    ext i
    simp only [signed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    _ ≤ average (fun u => a * peak s true (signed u x) + b * peak s true (signed u y)) :=
      avg_mono fun u => h u ▸ peak_mix s (signed u x) (signed u y) ha hb
    _ = _ := by
      simp only [average, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

private def flip {n : ℕ} (b : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun c i := if b i then c i else !(c i)
  invFun c i := if b i then c i else !(c i)
  left_inv c := by ext i; cases hi : b i <;> simp [hi]
  right_inv c := by ext i; cases hi : b i <;> simp [hi]

private theorem weighted_vertex {n : ℕ} (s : Finset (Vec n)) (b : Fin n → Bool) :
    weighted s (fun i => sign (b i)) = weighted s 1 := by
  unfold weighted average
  congr 1
  have h (c : Fin n → Bool) : signed c (fun i => sign (b i)) = signed (flip b c) 1 := by
    ext i
    unfold signed flip
    change sign (c i) * sign (b i) = sign (if b i then c i else !(c i)) * 1
    cases b i <;> cases c i <;> norm_num [sign]
  simp_rw [h]
  exact (flip b).sum_comp (fun u => peak s true (signed u 1))

/-- A convex sign average achieves its cube bound at the sign vectors. -/
private theorem weighted_cube {n : ℕ} (s : Finset (Vec n)) (u : Vec n)
    (hu : ∀ i, |u i| ≤ 1) : weighted s u ≤ weighted s 1 := by
  let V : Set (Vec n) := univ.pi fun _ => ({-1, 1} : Set ℝ)
  have hV : V ⊆ {u | weighted s u ≤ weighted s 1} := by
    intro v hv
    let b : Fin n → Bool := fun i => decide (v i = 1)
    have h : v = fun i => sign (b i) := by
      ext i
      have hi := hv i (mem_univ i)
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with hi | hi <;> simp [b, sign, hi]
    change weighted s v ≤ weighted s 1
    rw [h, weighted_vertex]
  have hconv : Convex ℝ {u | weighted s u ≤ weighted s 1} := by
    intro x hx y hy a b ha hb hab
    change weighted s x ≤ weighted s 1 at hx
    change weighted s y ≤ weighted s 1 at hy
    change weighted s (a • x + b • y) ≤ weighted s 1
    calc
      _ ≤ a * weighted s x + b * weighted s y := weighted_mix s x y ha hb
      _ ≤ a * weighted s 1 + b * weighted s 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  apply convexHull_min hV hconv
  change u ∈ convexHull ℝ (univ.pi fun _ => ({-1, 1} : Set ℝ))
  rw [convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  exact abs_le.mp (hu i)

private theorem weighted_scale {n : ℕ} (s : Finset (Vec n)) (u : Vec n) {M : ℝ}
    (hM : 0 < M) (hu : ∀ i, |u i| ≤ M) :
    weighted s u ≤ M * weighted s 1 := by
  let v : Vec n := fun i => u i / M
  have hv : ∀ i, |v i| ≤ 1 := fun i => by
    dsimp [v]
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM, one_mul]
    exact hu i
  apply le_trans (b := M * weighted s v) _ (mul_le_mul_of_nonneg_left (weighted_cube s v hv) hM.le)
  unfold weighted
  rw [← avg_mul]
  apply avg_mono
  intro b
  refine peak_le (fun w hw => ?_) (mul_nonneg hM.le (peak_nonneg ..))
  have h (i : Fin n) : signed b u i = M * signed b v i := by
    simp only [signed, v]
    field_simp
  have hd : dot w (signed b u) = M * dot w (signed b v) := by
    simp only [dot, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [↓reduceIte, hd, abs_mul, abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left (by simpa using (le_peak (s := s) (b := true)
    (w := signed b v) (Or.inr hw))) hM.le


private theorem gaussian_eval {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun g : Vec n => g i) (gaussian n) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i

private theorem gaussian_signed {n : ℕ} (b : Fin n → Bool) :
    MeasurePreserving (signed b) (gaussian n) (gaussian n) := by
  apply measurePreserving_pi
  intro i
  cases hi : b i
  · have h : (HMul.hMul (sign false) : ℝ → ℝ) = fun x => -x := by
      funext x
      norm_num [sign]
    rw [h]
    exact ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  · have h : (HMul.hMul (sign true) : ℝ → ℝ) = id := by
      funext x
      norm_num [sign]
    rw [h]
    exact MeasurePreserving.id _

private theorem gaussian_exp_int {n : ℕ} (i : Fin n) (t : ℝ) :
    Integrable (fun g : Vec n => Real.exp (t * g i)) (gaussian n) :=
  (gaussian_eval i).integrable_comp_of_integrable (integrable_exp_mul_gaussianReal t)

private theorem gaussian_exp_mean {n : ℕ} (i : Fin n) (t : ℝ) :
    (∫ g : Vec n, Real.exp (t * g i) ∂gaussian n) = Real.exp (t ^ 2 / 2) := by
  have hp := gaussian_eval i
  let φ : Vec n → ℝ := fun g => g i
  have hφ : Measurable φ := hp.measurable
  have hExp : Continuous (fun x : ℝ => Real.exp (t * x)) := by fun_prop
  calc
    _ = ∫ x : ℝ, Real.exp (t * x) ∂Measure.map φ (gaussian n) :=
      (integral_map hφ.aemeasurable hExp.aestronglyMeasurable).symm
    _ = _ := by
      change (∫ x : ℝ, Real.exp (t * x) ∂Measure.map (fun g : Vec n => g i) (gaussian n)) = _
      rw [hp.map_eq]
      have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
      simpa [mgf] using h

private theorem gaussian_abs_int {n : ℕ} (i : Fin n) :
    Integrable (fun g : Vec n => |g i|) (gaussian n) := by
  have h := (gaussian_exp_int i 1).add (gaussian_exp_int i (-1))
  have hc : Continuous (fun g : Vec n => |g i|) := (continuous_apply i).abs
  apply h.mono' hc.aestronglyMeasurable
  filter_upwards [] with g
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, one_mul, neg_one_mul]
  cases le_total 0 (g i) with
  | inl h =>
    rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp (g i), Real.exp_pos (-(g i))]
  | inr h =>
    rw [abs_of_nonpos h]
    linarith [Real.add_one_le_exp (-(g i)), Real.exp_pos (g i)]

private theorem integrable_peak {n : ℕ} (s : Finset (Vec n)) (b : Bool) :
    Integrable (peak s b) (gaussian n) := by
  classical
  let D (g : Vec n) : ℝ := ∑ v ∈ insert 0 s, ∑ i, |v i| * |g i|
  have h : Integrable D (gaussian n) := by
    apply integrable_finsetSum
    intro v _
    exact integrable_finsetSum _ fun i _ => (gaussian_abs_int i).const_mul _
  apply h.mono' (continuous_peak s b).aestronglyMeasurable
  filter_upwards [] with g
  rw [Real.norm_eq_abs, abs_of_nonneg (peak_nonneg ..)]
  refine peak_le (fun v hv => ?_) (by dsimp [D]; positivity)
  have hv' : v ∈ insert 0 s := Finset.mem_insert_of_mem hv
  have hs : |dot v g| ≤ ∑ i, |v i| * |g i| := by
    simpa only [dot, abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun i => v i * g i) Finset.univ)
  have ht : (∑ i, |v i| * |g i|) ≤ D g :=
    Finset.single_le_sum (f := fun u : Vec n => ∑ i, |u i| * |g i|)
      (fun _ _ => by positivity) hv'
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (le_abs_self _).trans (hs.trans ht)
  · exact hs.trans ht

private theorem integrate_weighted {n : ℕ} (s : Finset (Vec n)) :
    (∫ g, weighted s g ∂gaussian n) = ∫ g, peak s true g ∂gaussian n := by
  have hoff (b : Fin n → Bool) :
      Integrable (fun g => peak s true (signed b g)) (gaussian n) := by
    exact (gaussian_signed b).integrable_comp_of_integrable (integrable_peak s true)
  have hmean (b : Fin n → Bool) :
      (∫ g, peak s true (signed b g) ∂gaussian n) = ∫ g, peak s true g ∂gaussian n := by
    have hp := gaussian_signed b
    calc
      _ = ∫ g, peak s true g ∂Measure.map (signed b) (gaussian n) :=
        (integral_map hp.measurable.aemeasurable (continuous_peak s true).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]
  simp only [weighted, average, integral_div, integral_finsetSum _ (fun i _ => hoff i),
    hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def gaussianEnvelope {n : ℕ} (g : Vec n) : ℝ :=
  Real.log n + (∑ i, (Real.exp (1 * g i) + Real.exp (-1 * g i))) / n

private theorem envelope_bound {n : ℕ} (hn : 2 ≤ n) (g : Vec n) (i : Fin n) :
    |g i| ≤ gaussianEnvelope g := by
  have hn' : (0 : ℝ) < n := by positivity
  have hh := Real.add_one_le_exp (|g i| - Real.log n)
  rw [Real.exp_sub, Real.exp_log hn'] at hh
  have hi : Real.exp |g i| ≤ Real.exp (1 * g i) + Real.exp (-1 * g i) := by
    rcases le_total 0 (g i) with h | h
    · simp [abs_of_nonneg h, le_add_of_nonneg_right (Real.exp_pos _).le]
    · simp [abs_of_nonpos h, le_add_of_nonneg_left (Real.exp_pos _).le]
  have hs : Real.exp |g i| ≤ ∑ j, (Real.exp (1 * g j) + Real.exp (-1 * g j)) :=
    hi.trans (Finset.single_le_sum (f := fun j => Real.exp (1 * g j) + Real.exp (-1 * g j))
      (fun _ _ => by positivity) (Finset.mem_univ i))
  have hd := div_le_div_of_nonneg_right hs hn'.le
  unfold gaussianEnvelope
  linarith

private theorem gaussian_rad {n : ℕ} (hn : 2 ≤ n) (s : Finset (Vec n)) :
    width s ≤ (Real.log n + 2 * Real.exp (1 / 2)) * ((n : ℝ) * rad s) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hpos (g : Vec n) : 0 < gaussianEnvelope g := by
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsum : 0 ≤ (∑ i, (Real.exp (1 * g i) + Real.exp (-1 * g i))) / (n : ℝ) := by positivity
    unfold gaussianEnvelope
    linarith
  have heterm (i : Fin n) : Integrable
      (fun g : Vec n => Real.exp (1 * g i) + Real.exp (-1 * g i)) (gaussian n) :=
    (gaussian_exp_int i 1).add (gaussian_exp_int i (-1))
  have : IsProbabilityMeasure (gaussian n) := by unfold gaussian; infer_instance
  have hei : Integrable (@gaussianEnvelope n) (gaussian n) :=
    (integrable_const _).add ((integrable_finsetSum _ (fun i _ => heterm i)).div_const _)
  have hp (b : Fin n → Bool) : Integrable (fun g => peak s true (signed b g)) (gaussian n) := by
    exact (gaussian_signed b).integrable_comp_of_integrable (integrable_peak s true)
  have hwi : Integrable (weighted s) (gaussian n) :=
    (integrable_finsetSum _ (fun i _ => hp i)).div_const _
  have hmean : (∫ g, gaussianEnvelope g ∂gaussian n) = Real.log n + 2 * Real.exp (1 / 2) := by
    unfold gaussianEnvelope
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ (fun i _ => heterm i)).div_const _)]
    simp only [integral_const, probReal_univ, one_smul, integral_div,
      integral_finsetSum _ (fun i _ => heterm i), integral_add (gaussian_exp_int _ 1) (gaussian_exp_int _ (-1)),
      gaussian_exp_mean]
    norm_num [Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  have hr : weighted s 1 = (n : ℝ) * rad s := by
    have h :
        weighted s 1 = average (fun b : Fin n → Bool => peak s true (fun i => sign (b i))) := by
      unfold weighted
      congr 1
      funext b
      congr 1
      funext i
      simp [signed]
    rw [h, rad, mul_div_cancel₀ _ hn'.ne']
  calc
    width s ≤ ∫ g, peak s true g ∂gaussian n := by
      apply integral_mono (integrable_peak s false) (integrable_peak s true)
      intro g
      refine peak_le (fun v hv => ?_) (peak_nonneg ..)
      exact (le_abs_self _).trans (by simpa using (le_peak (s := s) (b := true) (w := g) (Or.inr hv)))
    _ ≤ ∫ g, gaussianEnvelope g * weighted s 1 ∂gaussian n := by
      rw [← integrate_weighted]
      exact integral_mono hwi (hei.mul_const _) fun g =>
        weighted_scale s g (hpos g) (envelope_bound hn g)
    _ = _ := by rw [integral_mul_const, hmean, hr]


private theorem cover_pack {n : ℕ} {S : Set (Vec n)} {t : ℝ} {k : ℕ}
    (ht : 0 ≤ t) (h : CoverLower S t k) : PackLower S t k := by
  classical
  have build : ∀ j ≤ k, ∃ s : Finset (Vec n),
      (↑s : Set (Vec n)) ⊆ S ∧ s.card = j ∧ Separated empirical t s := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅, by simp, rfl, by simp [Separated]⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, hs, hc, hd⟩ := ih (by omega)
      have hnot : ¬ (∀ v ∈ S, ∃ w ∈ s, empirical v w ≤ t) := fun hnet => by
        have := h s hs hnet
        omega
      push Not at hnot
      obtain ⟨v, hv, hfar⟩ := hnot
      have hvs : v ∉ s := fun hm => by
        have hh := hfar v hm
        simp [empirical] at hh
        linarith
      refine ⟨insert v s, ?_, by simp [Finset.card_insert_of_notMem hvs, hc], ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv
        · exact hs hu
      · intro a ha b hb hab
        change a ∈ insert v s at ha
        change b ∈ insert v s at hb
        rcases Finset.mem_insert.mp ha with rfl | has
        · rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact (hab rfl).elim
          · exact hfar b hbs
        ·
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · have he (u w : Vec n) : empirical u w = empirical w u := by
              unfold empirical
              congr 1
              exact Finset.sum_congr rfl fun i _ => abs_sub_comm (u i) (w i)
            rw [he]
            exact hfar a has
          · exact hd has hbs hab
  obtain ⟨s, hs, hc, hd⟩ := build k le_rfl
  exact ⟨s, hs, hc.ge, hd⟩

private theorem empirical_euclidean {n : ℕ} (hn : 2 ≤ n) (v w : Vec n) :
    Real.sqrt n * empirical v w ≤ euclidean v w := by
  have hn' : (0 : ℝ) < n := by positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => |v i - w i|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
  have hsq' : (euclidean v w) ^ 2 = ∑ i, (v i - w i) ^ 2 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ empirical v w := by unfold empirical; positivity
  have hnn' : 0 ≤ euclidean v w := Real.sqrt_nonneg _
  have hm : (Real.sqrt n * empirical v w) ^ 2 ≤ (euclidean v w) ^ 2 := by
    rw [mul_pow, hsq, hsq', empirical, div_pow]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right h hn'.le]
  exact le_of_sq_le_sq hm hnn'

private theorem fixed_bound {C : ℝ} (hC : 0 < C) (hG : GaussianMinoration C)
    {n : ℕ} (hn : 2 ≤ n) {S : Set (Vec n)} {t : ℝ} {k : ℕ} {r : ℝ}
    (ht : 0 < t) (hr : RadUpper S r) (hk : PackLower S t k ∨ CoverLower S t k) :
    entropy n k t ≤ (C * (1 + 2 * Real.exp (1 / 2) / Real.log 2)) * Real.log n * r := by
  have hn' : (0 : ℝ) < n := by positivity
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hp := hk.elim id (cover_pack ht.le)
  obtain ⟨s, hs, hks, hsep⟩ := hp
  have hr' := hr s hs
  have hr0 : 0 ≤ r := (show 0 ≤ rad s by
    unfold rad average
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg ..)
      (by positivity)) hn'.le).trans hr'
  have he : Separated euclidean (Real.sqrt n * t) s := by
    intro v hv w hw hne
    exact (mul_lt_mul_of_pos_left (hsep hv hw hne) hsqrt).trans_le (empirical_euclidean hn v w)
  have hG' := hG n s (Real.sqrt n * t) (mul_pos hsqrt ht) he
  have hh := hG'.trans (mul_le_mul_of_nonneg_left (gaussian_rad hn s) hC.le)
  have hmono : Real.log (k : ℝ) ≤ Real.log (s.card : ℝ) := by
    by_cases h : k = 0
    · simpa [h] using (show 0 ≤ Real.log (s.card : ℝ) from by
        by_cases hc : s.card = 0
        · simp [hc]
        · apply Real.log_nonneg
          exact_mod_cast (show 1 ≤ s.card by omega))
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hks)
  have hh' : Real.sqrt n * t * Real.sqrt (Real.log (k : ℝ)) ≤
      C * ((Real.log n + 2 * Real.exp (1 / 2)) * ((n : ℝ) * rad s)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (mul_pos hsqrt ht).le).trans hh
  have hlogbound : Real.log n + 2 * Real.exp (1 / 2) ≤
      (1 + 2 * Real.exp (1 / 2) / Real.log 2) * Real.log n := by
    have hm := mul_le_mul_of_nonneg_left hlog (show
      0 ≤ 2 * Real.exp (1 / 2) / Real.log 2 by positivity)
    have heq : 2 * Real.exp (1 / 2) / Real.log 2 * Real.log 2 = 2 * Real.exp (1 / 2) := by
      field_simp
    rw [heq] at hm
    linarith
  rw [entropy, Real.sqrt_div (by
    by_cases h : k = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))]
  have hh'' : t * (Real.sqrt (Real.log (k : ℝ)) / Real.sqrt n) ≤
      C * (Real.log n + 2 * Real.exp (1 / 2)) * rad s := by
    rw [← mul_div_assoc, div_le_iff₀ hsqrt]
    have hh''' := (mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr hsqrt.le))
    have hsq := Real.sq_sqrt hn'.le
    have hns : (n : ℝ) / Real.sqrt n = Real.sqrt n :=
      (div_eq_iff hsqrt.ne').2 (by nlinarith only [hsq])
    calc
      _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * t * Real.sqrt (Real.log (k : ℝ))) := by
        field_simp
      _ ≤ (Real.sqrt n)⁻¹ * (C * ((Real.log n + 2 * Real.exp (1 / 2)) * ((n : ℝ) * rad s))) := hh'''
      _ = (C * (Real.log n + 2 * Real.exp (1 / 2)) * rad s) *
          ((n : ℝ) / Real.sqrt n) := by ring
      _ = _ := by rw [hns]
  have hcoef : 0 ≤ C * (Real.log n + 2 * Real.exp (1 / 2)) := by
    exact mul_nonneg hC.le (by linarith [Real.exp_pos (1 / 2 : ℝ)])
  calc
    _ ≤ C * (Real.log n + 2 * Real.exp (1 / 2)) * rad s := hh''
    _ ≤ C * (Real.log n + 2 * Real.exp (1 / 2)) * r := mul_le_mul_of_nonneg_left hr' hcoef
    _ ≤ _ := by
      calc
        _ ≤ (C * ((1 + 2 * Real.exp (1 / 2) / Real.log 2) * Real.log n)) * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogbound hC.le) hr0
        _ = _ := by ring


private def rare {m : ℕ} (a : Fin (m + 2)) : ℝ := if a = 0 then 1 else 0

private theorem rare_nonneg {m : ℕ} (a : Fin (m + 2)) : 0 ≤ rare a := by
  unfold rare
  split <;> norm_num

private theorem supDist_zero_rare {m : ℕ} :
    supDist (0 : Fin (m + 2) → ℝ) rare = 1 := by
  apply le_antisymm
  · unfold supDist
    apply Finset.sup'_le
    intro a _
    simp only [Pi.zero_apply, zero_sub, abs_neg]
    unfold rare
    split <;> norm_num
  · have hle := Finset.le_sup'
      (fun a : Fin (m + 2) => |(0 : Fin (m + 2) → ℝ) a - rare a|)
      (Finset.mem_univ (0 : Fin (m + 2)))
    have hone : |(0 : Fin (m + 2) → ℝ) (0 : Fin (m + 2)) - rare (0 : Fin (m + 2))| = 1 := by
      simp [rare]
    rw [hone] at hle
    unfold supDist
    exact hle

private theorem supDist_rare_zero {m : ℕ} :
    supDist rare (0 : Fin (m + 2) → ℝ) = 1 := by
  apply le_antisymm
  · unfold supDist
    apply Finset.sup'_le
    intro a _
    simp only [Pi.zero_apply, sub_zero]
    rw [abs_of_nonneg (rare_nonneg a)]
    unfold rare
    split <;> norm_num
  · have hle := Finset.le_sup'
      (fun a : Fin (m + 2) => |rare a - (0 : Fin (m + 2) → ℝ) a|)
      (Finset.mem_univ (0 : Fin (m + 2)))
    have hone : |rare (0 : Fin (m + 2)) - (0 : Fin (m + 2) → ℝ) (0 : Fin (m + 2))| = 1 := by
      simp [rare]
    rw [hone] at hle
    unfold supDist
    exact hle

private theorem rare_avg {m : ℕ} :
    average (fun z : Fin 2 → Fin (m + 2) => (∑ i, rare (z i)) / 2) =
      1 / ((m : ℝ) + 2) := by
  classical
  let E : ((Fin 2 → Fin (m + 2)) ≃ (Fin (m + 2) × Fin (m + 2))) :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := by intro z; funext i; fin_cases i <;> rfl
      right_inv := by intro p; cases p; rfl }
  let f : Fin (m + 2) × Fin (m + 2) → ℝ := fun p => (rare p.1 + rare p.2) / 2
  have h : (∑ z : Fin 2 → Fin (m + 2), (∑ i, rare (z i)) / 2) =
      ∑ p, f p := by
    simpa only [Fin.sum_univ_two, f, E, Equiv.coe_fn_mk] using E.sum_comp f
  have hsum : (∑ a : Fin (m + 2), rare a) = 1 := by simp [rare]
  have hcard : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hrow (a : Fin (m + 2)) :
      (∑ b : Fin (m + 2), f (a, b)) = (((m : ℝ) + 2) * rare a + 1) / 2 := by
    dsimp [f]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, hsum]
    simp [nsmul_eq_mul]
  unfold average
  rw [h, Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

/-- The two functions differ at a single point of a growing uniform domain.
Their worst-sample separation remains one, while their mean complexity tends
to zero. -/
private theorem rare_counter (K : ℝ) (hK : 0 < K) :
    ∃ (m : ℕ) (F : Finset (Fin (m + 2) → ℝ))
      (t : ℝ) (k : (Fin 2 → Fin (m + 2)) → ℕ) (x y : Fin 2 → Fin (m + 2)),
      0 < t ∧
      (∀ z, PackLower (evaluations (↑F) z) t (k z) ∧
        CoverLower (evaluations (↑F) z) t (k z)) ∧
      K * Real.log 2 * rad (finiteEvaluations F x) <
        average (fun z => entropy 2 (k z) t) ∧
      K * Real.log 2 * average (fun z : Fin 2 → Fin (m + 2) => rad (finiteEvaluations F z)) <
        entropy 2 (k y) t ∧
      SupPackLower (↑F : Set (Fin (m + 2) → ℝ)) t 2 ∧
      SupCoverLower (↑F : Set (Fin (m + 2) → ℝ)) t 2 ∧
      K * Real.log 2 * rad (finiteEvaluations F x) < entropy 2 2 t ∧
      K * Real.log 2 * average (fun z : Fin 2 → Fin (m + 2) => rad (finiteEvaluations F z)) <
        entropy 2 2 t := by
  classical
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  have hv : 0 < entropy 2 2 t := mul_pos ht (Real.sqrt_pos.2 (by positivity))
  obtain ⟨m, hm⟩ := exists_nat_gt (K * Real.log 2 / entropy 2 2 t)
  let D := Fin (m + 2)
  let x : Fin 2 → D := fun _ => 1
  let y : Fin 2 → D := fun _ => 0
  let v (z : Fin 2 → D) : Vec 2 := fun i => rare (z i)
  let F : Finset (D → ℝ) := {0, rare}
  let k (z : Fin 2 → D) : ℕ := if z = y then 2 else 1
  have hf (z : Fin 2 → D) : finiteEvaluations F z = {0, v z} := by
    unfold finiteEvaluations
    simp [F, v, Pi.zero_def]
  have hs (z : Fin 2 → D) : evaluations (↑F) z = {0, v z} := by
    ext w
    simp only [evaluations, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨f, hf⟩, rfl⟩
      change f ∈ F at hf
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by simp [F]⟩, rfl⟩
      · exact ⟨⟨rare, by simp [F]⟩, rfl⟩
  have hvy : v y = 1 := by funext i; simp [v, y, rare]
  have hysep : empirical (0 : Vec 2) (v y) = 1 ∧ empirical (v y) (0 : Vec 2) = 1 := by
    simp [hvy, empirical]
  have hne : (0 : Vec 2) ≠ v y := by
    intro he
    have h := congrFun he (0 : Fin 2)
    rw [hvy] at h
    norm_num at h
  have hcount (z : Fin 2 → D) :
      PackLower (evaluations (↑F) z) t (k z) ∧ CoverLower (evaluations (↑F) z) t (k z) := by
    rw [hs]
    by_cases hz : z = y
    · subst z
      simp only [k, if_pos rfl]
      constructor
      · refine ⟨{0, v y}, by simp, by simp [hne], ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · contradiction
        · rw [hysep.1]; norm_num [t]
        · rw [hysep.2]; norm_num [t]
        · contradiction
      · intro s hsub hcov
        obtain ⟨a, ha, hda⟩ := hcov 0 (by simp)
        obtain ⟨b, hb, hdb⟩ := hcov (v y) (by simp)
        have ha' : a = 0 := by
          rcases hsub ha with ha' | ha'
          · exact ha'
          · rw [ha', hysep.1] at hda
            norm_num [t] at hda
        have hb' : b = v y := by
          rcases hsub hb with hb' | hb'
          · rw [hb', hysep.2] at hdb
            norm_num [t] at hdb
          · exact hb'
        have hsub' : ({0, v y} : Finset (Vec 2)) ⊆ s := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rwa [ha'] at ha
          · rwa [hb'] at hb
        simpa [hne] using Finset.card_le_card hsub'
    · simp only [k, if_neg hz]
      constructor
      · exact ⟨{0}, by simp, by simp, by simp [Separated]⟩
      · intro s _ hn
        obtain ⟨a, ha, _⟩ := hn 0 (by simp)
        exact Finset.one_le_card.mpr ⟨a, ha⟩
  have hne01 : (0 : D → ℝ) ≠ rare := by
    intro h
    have hh := congrFun h (0 : D)
    simp [rare] at hh
  have hsuppack : SupPackLower (↑F : Set (D → ℝ)) t 2 := by
    refine ⟨F, ?_, ?_, ?_⟩
    · intro u hu
      exact hu
    · simp [F, hne01]
    · intro a ha b hb hab
      have ham : a ∈ ({0, rare} : Finset (D → ℝ)) := by
        simpa [F] using ha
      have hbm : b ∈ ({0, rare} : Finset (D → ℝ)) := by
        simpa [F] using hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
      rcases ham with rfl | rfl <;> rcases hbm with rfl | rfl
      · contradiction
      · rw [supDist_zero_rare (m := m)]
        norm_num [t]
      · rw [supDist_rare_zero (m := m)]
        norm_num [t]
      · contradiction
  have hsupcover : SupCoverLower (↑F : Set (D → ℝ)) t 2 := by
    intro s hsub hcov
    obtain ⟨a, ha, hda⟩ := hcov 0 (by simp [F])
    obtain ⟨b, hb, hdb⟩ := hcov rare (by simp [F])
    have ham : a ∈ ({0, rare} : Finset (D → ℝ)) := by
      have hmem := hsub ha
      simpa [F] using hmem
    have hbm : b ∈ ({0, rare} : Finset (D → ℝ)) := by
      have hmem := hsub hb
      simpa [F] using hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
    have ha' : a = 0 := by
      rcases ham with rfl | rfl
      · rfl
      · rw [supDist_zero_rare (m := m)] at hda
        norm_num [t] at hda
    have hb' : b = rare := by
      rcases hbm with rfl | rfl
      · rw [supDist_rare_zero (m := m)] at hdb
        norm_num [t] at hdb
      · rfl
    have hsub' : ({0, rare} : Finset (D → ℝ)) ⊆ s := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rwa [ha'] at ha
      · rwa [hb'] at hb
    have hle := Finset.card_le_card hsub'
    have hc : ({0, rare} : Finset (D → ℝ)).card = 2 := by
      simp [hne01]
    omega
  have hrad (z : Fin 2 → D) :
      rad (finiteEvaluations F z) ≤ (∑ i, rare (z i)) / 2 := by
    rw [hf]
    unfold rad
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ average (fun _ : Fin 2 → Bool => ∑ i, rare (z i)) := by
        apply avg_mono
        intro b
        refine peak_le ?_ (Finset.sum_nonneg fun i _ => rare_nonneg (z i))
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp only [↓reduceIte, dot, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, abs_zero]
          exact Finset.sum_nonneg fun i _ => rare_nonneg (z i)
        · simp only [↓reduceIte, dot, v]
          simpa only [abs_mul, abs_of_nonneg (rare_nonneg _), sign_abs, mul_one] using
            (Finset.abs_sum_le_sum_abs (fun i => rare (z i) * sign (b i)) Finset.univ)
      _ = _ := by
        norm_num [average, Finset.sum_const, Fintype.card_fun, nsmul_eq_mul]
        ring
  have hradavg := (avg_mono hrad).trans_eq (rare_avg (m := m))
  have hx : rad (finiteEvaluations F x) ≤ 0 := by
    have h1 : (1 : D) ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      simp [D] at hh
    simpa [x, rare, h1] using hrad x
  have hy : entropy 2 (k y) t = entropy 2 2 t := by simp [k]
  have hxsup : K * Real.log 2 * rad (finiteEvaluations F x) < entropy 2 2 t :=
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le hlog.le) hx).trans_lt hv
  have havgsup :
      K * Real.log 2 * average (fun z : Fin 2 → D => rad (finiteEvaluations F z)) <
        entropy 2 2 t := by
    apply (mul_le_mul_of_nonneg_left hradavg (mul_nonneg hK.le hlog.le)).trans_lt
    rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 2)]
    have hh := (div_lt_iff₀ hv).mp hm
    nlinarith
  refine ⟨m, F, t, k, x, y, ht, hcount, ?_, ?_, hsuppack, hsupcover, hxsup, havgsup⟩
  · have hpos : 0 < average (fun z => entropy 2 (k z) t) := by
      unfold average
      apply div_pos _ (by positivity)
      have hsum : entropy 2 (k y) t ≤ ∑ z, entropy 2 (k z) t :=
        Finset.single_le_sum (f := fun z => entropy 2 (k z) t)
          (fun _ _ => mul_nonneg ht.le (Real.sqrt_nonneg _)) (Finset.mem_univ y)
      rw [hy] at hsum
      exact hv.trans_le hsum
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le hlog.le) hx).trans_lt hpos
  · rw [hy]
    exact havgsup

end OMA.S_mo_306747

open OMA.S_mo_306747

theorem OMA.solution : type_of% @OMA.S_mo_306747.main := by
  constructor
  · intro C hC hG
    let K : ℝ := C * (1 + 2 * Real.exp (1 / 2) / Real.log 2)
    have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hK, ?_, ?_⟩
    · intro n hn S t k r ht hr hk
      exact fixed_bound hC hG hn ht hr hk
    · intro D _ _ n hn F t k r ht hr hk
      rw [← avg_mul]
      exact avg_mono fun x => fixed_bound hC hG hn ht (hr x) (hk x)
  constructor
  · intro K hK
    obtain ⟨m, F, t, k, x, y, ht, hcount, hmixedfixed, hmixedavg,
      hsuppack, hsupcover, hxsup, havgsup⟩ := rare_counter K hK
    exact ⟨m, F, t, k, x, y, ht, hcount, hmixedfixed, hmixedavg⟩
  · intro K hK
    obtain ⟨m, F, t, k, x, y, ht, hcount, hmixedfixed, hmixedavg,
      hsuppack, hsupcover, hxsup, havgsup⟩ := rare_counter K hK
    exact ⟨m, F, t, x, ht, hsuppack, hsupcover, hxsup, havgsup⟩
