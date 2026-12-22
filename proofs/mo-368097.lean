import OMAStatements.S_mo_368097
import Mathlib

namespace R368097

open MeasureTheory

abbrev E := ℝ × ℝ × ℝ × ℝ × ℝ

def eX : E := (1, 0, 0, 0, 0)
def eY : E := (2, 0, 0, 0, 0)

def enc : OMA.S_mo_368097.State → E
  | .live m => (0, m.a, m.b, m.c, m.d)
  | .hitX => eX
  | .hitY => eY

noncomputable def liveE (r s a b c d u : ℝ) : E :=
  if u < 1/2 then
    if 2*u*(r+a+b) < a then (0, a - 2*u*(r+a+b), b, c, d)
    else if 2*u*(r+a+b) ≤ a + r then eX
    else (0, a, 2*u*(r+a+b) - a - r, c, d)
  else
    if (2*u-1)*(s+c+d) < c then (0, a, b, c - (2*u-1)*(s+c+d), d)
    else if (2*u-1)*(s+c+d) ≤ c + s then eY
    else (0, a, b, c, (2*u-1)*(s+c+d) - c - s)

noncomputable def stepE (r s : ℝ) (p : E) (u : ℝ) : E :=
  if p.1 = 0 then liveE r s p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 u else p

lemma stepE_live (r s a b c d u : ℝ) : stepE r s (0, a, b, c, d) u = liveE r s a b c d u := by
  rw [stepE, if_pos rfl]

lemma enc_step (r s : ℝ) (st : OMA.S_mo_368097.State) (u : ℝ) :
    enc (OMA.S_mo_368097.step r s st u) = stepE r s (enc st) u := by
  cases st with
  | live m =>
    show _ = stepE r s (0, m.a, m.b, m.c, m.d) u
    rw [stepE_live]
    simp only [OMA.S_mo_368097.step, liveE]
    split_ifs <;> rfl
  | hitX => simp [OMA.S_mo_368097.step, enc, stepE, eX]
  | hitY => simp [OMA.S_mo_368097.step, enc, stepE, eY]

lemma liveE_meas (r s : ℝ) :
    Measurable (fun q : E × ℝ => liveE r s q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2) := by
  unfold liveE
  refine Measurable.ite ?_ (Measurable.ite ?_ ?_ (Measurable.ite ?_ ?_ ?_))
    (Measurable.ite ?_ ?_ (Measurable.ite ?_ ?_ ?_))
  all_goals first
    | fun_prop
    | exact measurableSet_lt (by fun_prop) (by fun_prop)
    | exact measurableSet_le (by fun_prop) (by fun_prop)

lemma stepE_meas (r s : ℝ) : Measurable (fun q : E × ℝ => stepE r s q.1 q.2) := by
  unfold stepE
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (liveE_meas r s)
    measurable_fst

noncomputable def runE (r s : ℝ) (p : E) (u : ℕ → ℝ) : ℕ → E
  | 0 => p
  | k+1 => stepE r s (runE r s p u k) (u k)

noncomputable def runS (r s : ℝ) (st : OMA.S_mo_368097.State) (u : ℕ → ℝ) :
    ℕ → OMA.S_mo_368097.State
  | 0 => st
  | k+1 => OMA.S_mo_368097.step r s (runS r s st u k) (u k)

lemma run_eq (r s : ℝ) (m : OMA.S_mo_368097.Margins) (u : ℕ → ℝ) (k : ℕ) :
    OMA.S_mo_368097.run r s m u k = runS r s (.live m) u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OMA.S_mo_368097.run, runS, ih]

lemma enc_runS (r s : ℝ) (st : OMA.S_mo_368097.State) (u : ℕ → ℝ) (k : ℕ) :
    enc (runS r s st u k) = runE r s (enc st) u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runS, runE, enc_step, ih]

lemma enc_eq_eX (st : OMA.S_mo_368097.State) : enc st = eX ↔ st = .hitX := by
  cases st <;> simp [enc, eX, eY]

lemma enc_eq_eY (st : OMA.S_mo_368097.State) : enc st = eY ↔ st = .hitY := by
  cases st <;> simp [enc, eX, eY]

lemma runE_shift (r s : ℝ) (p : E) (u : ℕ → ℝ) (k : ℕ) :
    runE r s p u (k+1) = runE r s (stepE r s p (u 0)) (fun t => u (t+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runE, ih]; rfl

lemma runE_congr (r s : ℝ) (p : E) (u u' : ℕ → ℝ) (k : ℕ) (h : ∀ t < k, u t = u' t) :
    runE r s p u k = runE r s p u' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runE]
    rw [ih (fun t ht => h t (by omega)), h k (by omega)]

lemma stepE_fix (r s : ℝ) (p : E) (hp : p.1 ≠ 0) (u : ℝ) : stepE r s p u = p := by
  simp [stepE, hp]

lemma runE_fix (r s : ℝ) (p : E) (hp : p.1 ≠ 0) (u : ℕ → ℝ) (k : ℕ) : runE r s p u k = p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runE, ih, stepE_fix r s p hp]

def ext (k : ℕ) (v : Fin k → ℝ) : ℕ → ℝ := fun t => if h : t < k then v ⟨t, h⟩ else 0

lemma ext_meas (k j : ℕ) : Measurable (fun v : Fin k → ℝ => ext k v j) := by
  by_cases h : j < k
  · simp only [ext, h, dif_pos]; exact measurable_pi_apply _
  · simp only [ext, h, dif_neg, not_false_eq_true]; exact measurable_const

lemma runE_meas (r s : ℝ) (k j : ℕ) :
    Measurable (fun q : E × (Fin k → ℝ) => runE r s q.1 (ext k q.2) j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    exact (stepE_meas r s).comp (ih.prodMk ((ext_meas k j).comp measurable_snd))

noncomputable def U : Measure ℝ := OMA.S_mo_368097.uniform

instance : IsProbabilityMeasure U := ⟨by simp [U, OMA.S_mo_368097.uniform]⟩

noncomputable def QE (r s : ℝ) (c : E) (k : ℕ) (p : E) : ENNReal :=
  Measure.pi (fun _ : Fin k => U) {v | runE r s p (ext k v) k = c}

lemma QE_meas (r s : ℝ) (c : E) (k : ℕ) : Measurable (QE r s c k) := by
  have hT : MeasurableSet {q : E × (Fin k → ℝ) | runE r s q.1 (ext k q.2) k = c} :=
    runE_meas r s k k (measurableSet_singleton c)
  exact measurable_measure_prodMk_left hT

lemma ext_succ (r s : ℝ) (p : E) (k : ℕ) (v : Fin (k+1) → ℝ) :
    runE r s p (ext (k+1) v) (k+1) = runE r s (stepE r s p (v 0)) (ext k (Fin.tail v)) k := by
  rw [runE_shift]
  apply runE_congr
  intro t ht
  simp [ext, ht, Fin.tail]

lemma QE_succ (r s : ℝ) (c : E) (k : ℕ) (p : E) :
    QE r s c (k+1) p = ∫⁻ u, QE r s c k (stepE r s p u) ∂U := by
  have hT : MeasurableSet {q : ℝ × (Fin k → ℝ) | runE r s (stepE r s p q.1) (ext k q.2) k = c} :=
    ((runE_meas r s k k).comp ((stepE_meas r s).comp (measurable_const.prodMk measurable_fst)
      |>.prodMk measurable_snd)) (measurableSet_singleton c)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => U) 0
  have hset : {v : Fin (k+1) → ℝ | runE r s p (ext (k+1) v) (k+1) = c} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0) ⁻¹'
        {q : ℝ × (Fin k → ℝ) | runE r s (stepE r s p q.1) (ext k q.2) k = c} := by
    ext v
    show runE r s p (ext (k+1) v) (k+1) = c ↔ _
    rw [ext_succ r s p k v]
    simp [MeasurableEquiv.piFinSuccAbove_apply]
  unfold QE
  rw [hset, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
  rfl

lemma QE_le (r s : ℝ) (c : E) (k : ℕ) (p : E) : QE r s c k p ≤ 1 := prob_le_one

noncomputable def X (r s : ℝ) (c : E) (k : ℕ) (p : E) : ℝ := (QE r s c k p).toReal

lemma X_succ (r s : ℝ) (c : E) (k : ℕ) (p : E) :
    X r s c (k+1) p = ∫ u, X r s c k (stepE r s p u) ∂U := by
  unfold X
  rw [QE_succ, integral_toReal]
  · exact ((QE_meas r s c k).comp ((stepE_meas r s).comp
      (measurable_const.prodMk measurable_id))).aemeasurable
  · exact Filter.Eventually.of_forall fun u => (QE_le r s c k _).trans_lt ENNReal.one_lt_top

lemma X_meas (r s : ℝ) (c : E) (k : ℕ) : Measurable (X r s c k) :=
  (QE_meas r s c k).ennreal_toReal

lemma X_nonneg (r s : ℝ) (c : E) (k : ℕ) (p : E) : 0 ≤ X r s c k p := ENNReal.toReal_nonneg

lemma X_le_one (r s : ℝ) (c : E) (k : ℕ) (p : E) : X r s c k p ≤ 1 := by
  unfold X
  have := QE_le r s c k p
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

lemma X_fix (r s : ℝ) (c : E) (k : ℕ) (p : E) (hp : p.1 ≠ 0) :
    X r s c k p = if p = c then 1 else 0 := by
  unfold X QE
  simp only [runE_fix r s p hp]
  split_ifs with h <;> simp [h]

lemma X_zero (r s : ℝ) (c : E) (p : E) : X r s c 0 p = if p = c then 1 else 0 := by
  unfold X QE
  simp only [runE]
  split_ifs with h <;> simp [h]

end R368097

namespace R368097

open MeasureTheory

lemma bdd_ii (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (p q : ℝ) :
    IntervalIntegrable f volume p q := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp [Set.uIoc])
    hf.aestronglyMeasurable (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma bdd_io (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (p q : ℝ) :
    IntegrableOn f (Set.Icc p q) volume :=
  Measure.integrableOn_of_bounded (M := C) (by simp)
    hf.aestronglyMeasurable (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma Icc_eq (f : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) :
    ∫ x in (0:ℝ)..A, f x = ∫ x in Set.Icc 0 A, f x := by
  rw [intervalIntegral.integral_of_le hA, integral_Icc_eq_integral_Ioc]

lemma piece_inc (g f : ℝ → ℝ) (lo hi α β A : ℝ) (hlh : lo ≤ hi) (hβ : 0 < β) (hA : 0 ≤ A)
    (hlo : β * lo - α = 0) (hhi : β * hi - α = A)
    (h : ∀ u, lo < u → u < hi → g u = f (β * u - α)) :
    ∫ u in lo..hi, g u = β⁻¹ * ∫ x in Set.Icc 0 A, f x := by
  have e : ∫ u in lo..hi, g u = ∫ u in lo..hi, f (β * u - α) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume hi] with u hne hu
    rw [Set.uIoc_of_le hlh] at hu
    exact h u hu.1 (lt_of_le_of_ne hu.2 hne)
  rw [e, intervalIntegral.integral_comp_mul_sub f hβ.ne', hlo, hhi, Icc_eq f A hA, smul_eq_mul]

lemma piece_dec (g f : ℝ → ℝ) (lo hi α β A : ℝ) (hlh : lo ≤ hi) (hβ : 0 < β) (hA : 0 ≤ A)
    (hlo : α - β * lo = A) (hhi : α - β * hi = 0)
    (h : ∀ u, lo < u → u < hi → g u = f (α - β * u)) :
    ∫ u in lo..hi, g u = β⁻¹ * ∫ x in Set.Icc 0 A, f x := by
  have e : ∫ u in lo..hi, g u = ∫ u in lo..hi, f (α - β * u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume hi] with u hne hu
    rw [Set.uIoc_of_le hlh] at hu
    exact h u hu.1 (lt_of_le_of_ne hu.2 hne)
  rw [e, intervalIntegral.integral_comp_sub_mul f hβ.ne', hlo, hhi, Icc_eq f A hA, smul_eq_mul]

lemma piece_const (g : ℝ → ℝ) (lo hi K : ℝ) (hlh : lo ≤ hi)
    (h : ∀ u, lo < u → u < hi → g u = K) :
    ∫ u in lo..hi, g u = (hi - lo) * K := by
  have e : ∫ u in lo..hi, g u = ∫ u in lo..hi, K := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume hi] with u hne hu
    rw [Set.uIoc_of_le hlh] at hu
    exact h u hu.1 (lt_of_le_of_ne hu.2 hne)
  rw [e, intervalIntegral.integral_const, smul_eq_mul]

lemma formula (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (Φ : E → ℝ) (hΦ : Measurable Φ) (C : ℝ) (hC : ∀ p, |Φ p| ≤ C) :
    ∫ u in Set.Icc (0:ℝ) 1, Φ (stepE r s (0, a, b, c, d) u) =
      (r * Φ eX + (∫ x in Set.Icc 0 a, Φ (0, x, b, c, d)) + ∫ x in Set.Icc 0 b, Φ (0, a, x, c, d)) /
          (2*(r+a+b)) +
      (s * Φ eY + (∫ x in Set.Icc 0 c, Φ (0, a, b, x, d)) + ∫ x in Set.Icc 0 d, Φ (0, a, b, c, x)) /
          (2*(s+c+d)) := by
  have hL : 0 < r + a + b := by linarith
  have hM : 0 < s + c + d := by linarith
  have hL2 : 0 < 2 * (r + a + b) := by linarith
  have hM2 : 0 < 2 * (s + c + d) := by linarith
  set g : ℝ → ℝ := fun u => Φ (stepE r s (0, a, b, c, d) u) with hg
  have hgm : Measurable g :=
    hΦ.comp ((stepE_meas r s).comp (measurable_const.prodMk measurable_id))
  have hgi : ∀ p q : ℝ, IntervalIntegrable g volume p q := bdd_ii g hgm C (fun u => hC _)
  have gv : ∀ u, g u = Φ (liveE r s a b c d u) := fun u => by simp only [hg, stepE_live]
  set t1 := a / (2 * (r + a + b)) with ht1
  set t2 := (a + r) / (2 * (r + a + b)) with ht2
  set t4 := 1/2 + c / (2 * (s + c + d)) with ht4
  set t5 := 1/2 + (c + s) / (2 * (s + c + d)) with ht5
  have k1 : ∀ u, u < t1 ↔ 2*u*(r+a+b) < a := fun u => by
    rw [ht1, lt_div_iff₀ hL2]; constructor <;> intro h <;> linarith
  have k2 : ∀ u, u < t2 ↔ 2*u*(r+a+b) < a + r := fun u => by
    rw [ht2, lt_div_iff₀ hL2]; constructor <;> intro h <;> linarith
  have k4 : ∀ u, u < t4 ↔ (2*u-1)*(s+c+d) < c := fun u => by
    rw [ht4, ← sub_lt_iff_lt_add', lt_div_iff₀ hM2]; constructor <;> intro h <;> linarith
  have k5 : ∀ u, u < t5 ↔ (2*u-1)*(s+c+d) < c + s := fun u => by
    rw [ht5, ← sub_lt_iff_lt_add', lt_div_iff₀ hM2]; constructor <;> intro h <;> linarith
  have h01 : 0 ≤ t1 := by positivity
  have h12 : t1 ≤ t2 := by rw [ht1, ht2]; gcongr; linarith
  have h23 : t2 ≤ 1/2 := by
    rw [ht2, div_le_iff₀ hL2]; linarith
  have h34 : (1:ℝ)/2 ≤ t4 := by rw [ht4]; have : 0 ≤ c / (2 * (s + c + d)) := by positivity
                                linarith
  have h45 : t4 ≤ t5 := by rw [ht4, ht5]; gcongr; linarith
  have h56 : t5 ≤ 1 := by
    rw [ht5]; have : (c + s) / (2 * (s + c + d)) ≤ 1/2 := by rw [div_le_iff₀ hM2]; linarith
    linarith
  -- the six pieces
  have P1 : ∫ u in (0:ℝ)..t1, g u = (2*(r+a+b))⁻¹ * ∫ x in Set.Icc 0 a, Φ (0, x, b, c, d) := by
    apply piece_dec g (fun x => Φ (0, x, b, c, d)) 0 t1 a (2*(r+a+b)) a h01 hL2 ha (by ring)
      (by rw [ht1]; field_simp; ring)
    intro u hu1 hu2
    have hx := (k1 u).1 hu2
    have hh : u < 1/2 := by linarith
    rw [gv, liveE, if_pos hh, if_pos hx, show a - 2*u*(r+a+b) = a - 2*(r+a+b)*u by ring]
  have P2 : ∫ u in t1..t2, g u = (t2 - t1) * Φ eX := by
    apply piece_const g t1 t2 _ h12
    intro u hu1 hu2
    have hx1 : ¬ 2*u*(r+a+b) < a := fun h => absurd ((k1 u).2 h) (not_lt.2 hu1.le)
    have hx2 : 2*u*(r+a+b) ≤ a + r := ((k2 u).1 hu2).le
    have hh : u < 1/2 := by linarith
    rw [gv, liveE, if_pos hh, if_neg hx1, if_pos hx2]
  have P3 : ∫ u in t2..(1/2), g u = (2*(r+a+b))⁻¹ * ∫ x in Set.Icc 0 b, Φ (0, a, x, c, d) := by
    apply piece_inc g (fun x => Φ (0, a, x, c, d)) t2 (1/2) (a + r) (2*(r+a+b)) b h23 hL2 hb
      (by rw [ht2]; field_simp; ring) (by ring)
    intro u hu1 hu2
    have hx1 : ¬ 2*u*(r+a+b) < a := fun h => absurd ((k1 u).2 h) (by linarith)
    have hx2 : ¬ 2*u*(r+a+b) ≤ a + r := fun h => by
      have := (k2 u).2
      have h' : 2*u*(r+a+b) = a + r ∨ 2*u*(r+a+b) < a + r := h.eq_or_lt
      rcases h' with h' | h'
      · have : u = t2 := by rw [ht2, eq_div_iff hL2.ne']; linarith
        linarith
      · exact absurd (this h') (not_lt.2 hu1.le)
    rw [gv, liveE, if_pos hu2, if_neg hx1, if_neg hx2,
      show 2*u*(r+a+b) - a - r = 2*(r+a+b)*u - (a + r) by ring]
  have P4 : ∫ u in (1/2)..t4, g u = (2*(s+c+d))⁻¹ * ∫ x in Set.Icc 0 c, Φ (0, a, b, x, d) := by
    apply piece_dec g (fun x => Φ (0, a, b, x, d)) (1/2) t4 (c + (s+c+d)) (2*(s+c+d)) c h34 hM2 hc
      (by ring) (by rw [ht4]; field_simp; ring)
    intro u hu1 hu2
    have hy := (k4 u).1 hu2
    have hh : ¬ u < 1/2 := not_lt.2 hu1.le
    rw [gv, liveE, if_neg hh, if_pos hy,
      show c - (2*u-1)*(s+c+d) = (c + (s+c+d)) - 2*(s+c+d)*u by ring]
  have P5 : ∫ u in t4..t5, g u = (t5 - t4) * Φ eY := by
    apply piece_const g t4 t5 _ h45
    intro u hu1 hu2
    have hy1 : ¬ (2*u-1)*(s+c+d) < c := fun h => absurd ((k4 u).2 h) (not_lt.2 hu1.le)
    have hy2 : (2*u-1)*(s+c+d) ≤ c + s := ((k5 u).1 hu2).le
    have hh : ¬ u < 1/2 := by linarith
    rw [gv, liveE, if_neg hh, if_neg hy1, if_pos hy2]
  have P6 : ∫ u in t5..1, g u = (2*(s+c+d))⁻¹ * ∫ x in Set.Icc 0 d, Φ (0, a, b, c, x) := by
    apply piece_inc g (fun x => Φ (0, a, b, c, x)) t5 1 ((s+c+d) + c + s) (2*(s+c+d)) d h56 hM2 hd
      (by rw [ht5]; field_simp; ring) (by ring)
    intro u hu1 hu2
    have hy1 : ¬ (2*u-1)*(s+c+d) < c := fun h => absurd ((k4 u).2 h) (by linarith)
    have hy2 : ¬ (2*u-1)*(s+c+d) ≤ c + s := fun h => by
      rcases h.eq_or_lt with h' | h'
      · have : u = t5 := by rw [ht5]; field_simp; linarith
        linarith
      · exact absurd ((k5 u).2 h') (not_lt.2 hu1.le)
    have hh : ¬ u < 1/2 := by linarith
    rw [gv, liveE, if_neg hh, if_neg hy1, if_neg hy2,
      show (2*u-1)*(s+c+d) - c - s = 2*(s+c+d)*u - ((s+c+d)+c+s) by ring]
  have hsplit : ∫ u in (0:ℝ)..1, g u = (∫ u in (0:ℝ)..t1, g u) + (∫ u in t1..t2, g u) +
      (∫ u in t2..(1/2), g u) + (∫ u in (1/2)..t4, g u) + (∫ u in t4..t5, g u) +
      ∫ u in t5..1, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 t1) (hgi t1 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hgi t1 t2) (hgi t2 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hgi t2 (1/2)) (hgi (1/2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hgi (1/2) t4) (hgi t4 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hgi t4 t5) (hgi t5 1)]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hsplit,
    P1, P2, P3, P4, P5, P6]
  have e1 : t2 - t1 = r * (2*(r+a+b))⁻¹ := by rw [ht1, ht2]; field_simp; ring
  have e2 : t5 - t4 = s * (2*(s+c+d))⁻¹ := by rw [ht4, ht5]; field_simp; ring
  rw [e1, e2, div_eq_mul_inv, div_eq_mul_inv]
  ring

end R368097

namespace R368097

open MeasureTheory

lemma eX_ne_eY : eX ≠ eY := by simp [eX, eY]

lemma X_abs (r s : ℝ) (c : E) (k : ℕ) (p : E) : |X r s c k p| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [X_nonneg r s c k p, X_le_one r s c k p]

lemma X_int (r s : ℝ) (c : E) (k : ℕ) (p : E) :
    Integrable (fun u => X r s c k (stepE r s p u)) U :=
  Integrable.of_bound ((X_meas r s c k).comp ((stepE_meas r s).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
    (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using X_abs r s c k _)

lemma U_eq : U = volume.restrict (Set.Icc (0:ℝ) 1) := rfl

lemma XX_eX (r s : ℝ) (k : ℕ) : X r s eX k eX = 1 := by
  rw [X_fix r s eX k eX (by simp [eX])]; simp
lemma XX_eY (r s : ℝ) (k : ℕ) : X r s eX k eY = 0 := by
  rw [X_fix r s eX k eY (by simp [eY])]; simp [eX_ne_eY.symm]
lemma XY_eX (r s : ℝ) (k : ℕ) : X r s eY k eX = 0 := by
  rw [X_fix r s eY k eX (by simp [eX])]; simp [eX_ne_eY]
lemma XY_eY (r s : ℝ) (k : ℕ) : X r s eY k eY = 1 := by
  rw [X_fix r s eY k eY (by simp [eY])]; simp

lemma recur_eq (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    ∀ m : OMA.S_mo_368097.Margins, 0 ≤ m.a → 0 ≤ m.b → 0 ≤ m.c → 0 ≤ m.d →
      OMA.S_mo_368097.recur r s k m = X r s eX k (0, m.a, m.b, m.c, m.d) := by
  induction k with
  | zero =>
    intro m _ _ _ _
    rw [X_zero]
    simp [OMA.S_mo_368097.recur, eX]
  | succ k ih =>
    intro m ha hb hc hd
    have e1 : ∫ x in Set.Icc 0 m.a, OMA.S_mo_368097.recur r s k {m with a := x} =
        ∫ x in Set.Icc 0 m.a, X r s eX k (0, x, m.b, m.c, m.d) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => ih _ hx.1 hb hc hd
    have e2 : ∫ x in Set.Icc 0 m.b, OMA.S_mo_368097.recur r s k {m with b := x} =
        ∫ x in Set.Icc 0 m.b, X r s eX k (0, m.a, x, m.c, m.d) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => ih _ ha hx.1 hc hd
    have e3 : ∫ x in Set.Icc 0 m.c, OMA.S_mo_368097.recur r s k {m with c := x} =
        ∫ x in Set.Icc 0 m.c, X r s eX k (0, m.a, m.b, x, m.d) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => ih _ ha hb hx.1 hd
    have e4 : ∫ x in Set.Icc 0 m.d, OMA.S_mo_368097.recur r s k {m with d := x} =
        ∫ x in Set.Icc 0 m.d, X r s eX k (0, m.a, m.b, m.c, x) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => ih _ ha hb hc hx.1
    rw [X_succ, U_eq, formula r s hr hs m.a m.b m.c m.d ha hb hc hd _ (X_meas r s eX k) 1
      (X_abs r s eX k), XX_eX, XX_eY]
    simp only [OMA.S_mo_368097.recur]
    rw [e1, e2, e3, e4]
    ring

noncomputable def S (r s : ℝ) (k : ℕ) (p : E) : ℝ := 1 - X r s eX k p - X r s eY k p

lemma S_meas (r s : ℝ) (k : ℕ) : Measurable (S r s k) :=
  (measurable_const.sub (X_meas r s eX k)).sub (X_meas r s eY k)

lemma S_succ (r s : ℝ) (k : ℕ) (p : E) :
    S r s (k+1) p = ∫ u, S r s k (stepE r s p u) ∂U := by
  have h1 := X_int r s eX k p
  have h2 := X_int r s eY k p
  have e1 : ∫ u, (1 - X r s eX k (stepE r s p u) - X r s eY k (stepE r s p u)) ∂U =
      ∫ u, (1 - X r s eX k (stepE r s p u)) ∂U - ∫ u, X r s eY k (stepE r s p u) ∂U :=
    integral_sub ((integrable_const 1).sub h1) h2
  have e2 : ∫ u, (1 - X r s eX k (stepE r s p u)) ∂U =
      ∫ u, (1:ℝ) ∂U - ∫ u, X r s eX k (stepE r s p u) ∂U := integral_sub (integrable_const 1) h1
  unfold S
  show _ = ∫ u, (1 - X r s eX k (stepE r s p u) - X r s eY k (stepE r s p u)) ∂U
  rw [X_succ, X_succ, e1, e2]
  simp

lemma S_nonneg (r s : ℝ) (k : ℕ) : ∀ p, 0 ≤ S r s k p := by
  induction k with
  | zero =>
    intro p
    unfold S
    rw [X_zero, X_zero]
    by_cases h1 : p = eX
    · subst h1; simp [eX_ne_eY]
    · by_cases h2 : p = eY
      · subst h2; simp [eX_ne_eY.symm]
      · simp [h1, h2]
  | succ k ih =>
    intro p
    rw [S_succ]
    exact integral_nonneg fun u => ih _

lemma S_abs (r s : ℝ) (k : ℕ) (p : E) : |S r s k p| ≤ 3 := by
  unfold S
  have := X_abs r s eX k p
  have := X_abs r s eY k p
  rw [abs_le] at *
  constructor <;> linarith

lemma S_eX (r s : ℝ) (k : ℕ) : S r s k eX = 0 := by simp [S, XX_eX, XY_eX]
lemma S_eY (r s : ℝ) (k : ℕ) : S r s k eY = 0 := by simp [S, XX_eY, XY_eY]

lemma S_bound (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (k : ℕ) :
    ∀ a' b' c' d' : ℝ, 0 ≤ a' → a' ≤ a → 0 ≤ b' → b' ≤ b → 0 ≤ c' → c' ≤ c → 0 ≤ d' → d' ≤ d →
      S r s k (0, a', b', c', d') ≤ (1 - (r/(r+a+b) + s/(s+c+d))/2) ^ k := by
  set h := (r/(r+a+b) + s/(s+c+d))/2 with hh
  have hq1 : r/(r+a+b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq2 : s/(s+c+d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq : 0 ≤ 1 - h := by rw [hh]; linarith
  induction k with
  | zero =>
    intro a' b' c' d' _ _ _ _ _ _ _ _
    simp only [S, X_zero, pow_zero]
    simp [eX, eY]
  | succ k ih =>
    intro a' b' c' d' ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2
    set q := (1 - h) ^ k with hqdef
    have hq0 : 0 ≤ q := pow_nonneg hq k
    rw [S_succ, U_eq, formula r s hr hs a' b' c' d' ha1 hb1 hc1 hd1 _ (S_meas r s k) 3
      (S_abs r s k), S_eX, S_eY]
    have line : ∀ (f : ℝ → E) (A : ℝ), 0 ≤ A → Continuous f →
        (∀ x ∈ Set.Icc 0 A, S r s k (f x) ≤ q) → ∫ x in Set.Icc 0 A, S r s k (f x) ≤ A * q := by
      intro f A hA hf hle
      have := setIntegral_mono_on (μ := volume)
        (bdd_io (fun x => S r s k (f x)) ((S_meas r s k).comp hf.measurable) 3
          (fun x => S_abs r s k _) 0 A)
        (integrableOn_const (by simp)) measurableSet_Icc hle
      simpa [setIntegral_const, Real.volume_Icc, hA, mul_comm] using this
    have I1 := line (fun x => (0, x, b', c', d')) a' ha1 (by fun_prop)
      (fun x hx => ih x b' c' d' hx.1 (hx.2.trans ha2) hb1 hb2 hc1 hc2 hd1 hd2)
    have I2 := line (fun x => (0, a', x, c', d')) b' hb1 (by fun_prop)
      (fun x hx => ih a' x c' d' ha1 ha2 hx.1 (hx.2.trans hb2) hc1 hc2 hd1 hd2)
    have I3 := line (fun x => (0, a', b', x, d')) c' hc1 (by fun_prop)
      (fun x hx => ih a' b' x d' ha1 ha2 hb1 hb2 hx.1 (hx.2.trans hc2) hd1 hd2)
    have I4 := line (fun x => (0, a', b', c', x)) d' hd1 (by fun_prop)
      (fun x hx => ih a' b' c' x ha1 ha2 hb1 hb2 hc1 hc2 hx.1 (hx.2.trans hd2))
    have hL' : 0 < 2 * (r + a' + b') := by linarith
    have hM' : 0 < 2 * (s + c' + d') := by linarith
    have J1 : (r * 0 + (∫ x in Set.Icc 0 a', S r s k (0, x, b', c', d')) +
        ∫ x in Set.Icc 0 b', S r s k (0, a', x, c', d')) / (2 * (r + a' + b')) ≤
        q * ((a' + b') / (2 * (r + a' + b'))) := by
      rw [div_le_iff₀ hL', mul_assoc, div_mul_cancel₀ _ hL'.ne']
      linarith
    have J2 : (s * 0 + (∫ x in Set.Icc 0 c', S r s k (0, a', b', x, d')) +
        ∫ x in Set.Icc 0 d', S r s k (0, a', b', c', x)) / (2 * (s + c' + d')) ≤
        q * ((c' + d') / (2 * (s + c' + d'))) := by
      rw [div_le_iff₀ hM', mul_assoc, div_mul_cancel₀ _ hM'.ne']
      linarith
    have K1 : r/(r+a+b) ≤ r/(r+a'+b') :=
      div_le_div_of_nonneg_left hr.le (by linarith) (by linarith)
    have K2 : s/(s+c+d) ≤ s/(s+c'+d') :=
      div_le_div_of_nonneg_left hs.le (by linarith) (by linarith)
    have E1 : (a' + b') / (2 * (r + a' + b')) = 1/2 - (r/(r+a'+b'))/2 := by
      field_simp; ring
    have E2 : (c' + d') / (2 * (s + c' + d')) = 1/2 - (s/(s+c'+d'))/2 := by
      field_simp; ring
    have T : (a' + b') / (2 * (r + a' + b')) + (c' + d') / (2 * (s + c' + d')) ≤ 1 - h := by
      rw [E1, E2, hh]; linarith
    calc _ ≤ q * ((a' + b') / (2 * (r + a' + b'))) + q * ((c' + d') / (2 * (s + c' + d'))) :=
          add_le_add J1 J2
      _ = q * ((a' + b') / (2 * (r + a' + b')) + (c' + d') / (2 * (s + c' + d'))) := by ring
      _ ≤ q * (1 - h) := mul_le_mul_of_nonneg_left T hq0
      _ = (1 - h) ^ (k+1) := by rw [hqdef, pow_succ]

lemma X_mono (r s : ℝ) (k : ℕ) : ∀ p, X r s eX k p ≤ X r s eX (k+1) p := by
  induction k with
  | zero =>
    intro p
    rw [X_zero]
    by_cases h : p = eX
    · subst h; simp [XX_eX]
    · simp [h, X_nonneg]
  | succ k ih =>
    intro p
    rw [X_succ r s eX (k+1), X_succ r s eX k]
    exact integral_mono (X_int r s eX k p) (X_int r s eX (k+1) p) fun u => ih _

lemma X_tail (r s : ℝ) (n k : ℕ) : ∀ p, X r s eX (k+n) p ≤ X r s eX k p + S r s k p := by
  induction k with
  | zero =>
    intro p
    simp only [zero_add, S, X_zero]
    by_cases h : p = eY
    · subst h; simp [XX_eY, eX_ne_eY.symm]
    · by_cases h' : p = eX
      · subst h'; simp [XX_eX, eX_ne_eY]
      · simp [h, h', X_le_one]
  | succ k ih =>
    intro p
    have hXi := X_int r s eX k p
    have hSi : Integrable (fun u => S r s k (stepE r s p u)) U :=
      Integrable.of_bound ((S_meas r s k).comp ((stepE_meas r s).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable 3
          (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using S_abs r s k _)
    have e : ∫ u, X r s eX k (stepE r s p u) ∂U + ∫ u, S r s k (stepE r s p u) ∂U =
        ∫ u, (X r s eX k (stepE r s p u) + S r s k (stepE r s p u)) ∂U :=
      (integral_add hXi hSi).symm
    rw [show k + 1 + n = (k + n) + 1 by omega, X_succ, X_succ, S_succ, e]
    exact integral_mono (X_int r s eX (k+n) p) (hXi.add hSi) fun u => ih _

lemma hit_eq (r s : ℝ) (m : OMA.S_mo_368097.Margins) (k : ℕ) (c : E)
    (st : OMA.S_mo_368097.State) (hc : ∀ st', enc st' = c ↔ st' = st) :
    OMA.S_mo_368097.hitProb r s m k st = X r s c k (0, m.a, m.b, m.c, m.d) := by
  unfold OMA.S_mo_368097.hitProb X QE
  congr 2
  ext v
  change (OMA.S_mo_368097.run r s m (ext k v) k = st) ↔
    runE r s (0, m.a, m.b, m.c, m.d) (ext k v) k = c
  rw [run_eq, ← hc, enc_runS]
  rfl

end R368097

open R368097 in
theorem OMA.solution : type_of% @OMA.S_mo_368097.main := by
  intro r s m hr hs ha hb hc hd h
  have hX : ∀ k, OMA.S_mo_368097.hitProb r s m k OMA.S_mo_368097.State.hitX =
      X r s eX k (0, m.a, m.b, m.c, m.d) := fun k => hit_eq r s m k eX _ enc_eq_eX
  have hY : ∀ k, OMA.S_mo_368097.hitProb r s m k OMA.S_mo_368097.State.hitY =
      X r s eY k (0, m.a, m.b, m.c, m.d) := fun k => hit_eq r s m k eY _ enc_eq_eY
  set p0 : E := (0, m.a, m.b, m.c, m.d) with hp0
  have hR : ∀ k, OMA.S_mo_368097.recur r s k m = X r s eX k p0 :=
    fun k => recur_eq r s hr hs k m ha hb hc hd
  have hSb : ∀ k, S r s k p0 ≤ (1 - h) ^ k := fun k =>
    S_bound r s hr hs m.a m.b m.c m.d ha hb hc hd k m.a m.b m.c m.d ha le_rfl hb le_rfl hc le_rfl
      hd le_rfl
  have hpos : 0 < h := by
    have : 0 < r / (r + m.a + m.b) := div_pos hr (by linarith)
    have : 0 < s / (s + m.c + m.d) := div_pos hs (by linarith)
    show 0 < (r / (r + m.a + m.b) + s / (s + m.c + m.d)) / 2
    linarith
  have hle : h ≤ 1 := by
    have : r / (r + m.a + m.b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : s / (s + m.c + m.d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    show (r / (r + m.a + m.b) + s / (s + m.c + m.d)) / 2 ≤ 1
    linarith
  have hmono : Monotone (fun k => X r s eX k p0) := monotone_nat_of_le_succ fun k => X_mono r s k p0
  have hbdd : BddAbove (Set.range (fun k => X r s eX k p0)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact X_le_one r s eX k p0⟩
  set P := ⨆ k, X r s eX k p0 with hP
  have hXP : ∀ k, X r s eX k p0 ≤ P := fun k => le_ciSup hbdd k
  have hPX : ∀ k, P ≤ X r s eX k p0 + S r s k p0 := by
    intro k
    apply ciSup_le
    intro n
    by_cases hn : n ≤ k
    · linarith [hmono hn, S_nonneg r s k p0]
    · obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
      exact X_tail r s j k p0
  have hS0 : Filter.Tendsto (fun k => S r s k p0) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => S_nonneg r s k p0) hSb
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  have hXt : Filter.Tendsto (fun k => X r s eX k p0) Filter.atTop (nhds P) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨fun k => ⟨by rw [hX, hR], ?_⟩, P, ?_, ?_, ?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [hX, hY]; exact hSb k
  · exact (X_nonneg r s eX 0 p0).trans (hXP 0)
  · exact ciSup_le fun k => X_le_one r s eX k p0
  · simpa only [hX] using hXt
  · have : Filter.Tendsto (fun k => 1 - X r s eX k p0 - S r s k p0) Filter.atTop
        (nhds (1 - P - 0)) := (tendsto_const_nhds.sub hXt).sub hS0
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    rw [hY]; simp [S]
  · rw [hR]; exact hXP k
  · rw [hR]; exact (hPX k).trans (by linarith [hSb k])
