import OMAReductions.R_mo_234062_R2_H3_R1_H1_R1_H4_R1

/-!
# Lemma C (τ → 0), actual outer profile — Lean-ready statement + split glue (wDG run 8)

Profile (wDH7.2): for `m ≥ 30`, `ε = 1/m`, `β = m/(m+1)`, `c = √(1+a²)`, `R = √(a²+t²)`,
`g(t) = (c − R)(1 + a²/(2 m R²))`, `F(t) = (1 − β t) g(t)²` on `[0,1]`.
Lemma C: `∫₀¹ F(t) cos(ξ t) dt ≥ 0` for all real `ξ`
(equivalently `I(ξ) = ∫₀¹ F''(t)(1 − cos ξt) dt = ξ² ∫₀¹ F cos ξt ≥ 0`, two integrations by parts, `F(1) = F'(1) = 0`),
in the outer regime `a·m ≥ L0(m) = (2/3)(0.52 m)^{1/4}` ⟺ `2025 a⁴ m³ ≥ 208`.
Split used by the proof: END 1 (`0 ≤ ξ ≤ 157/50 < π`, all `a`), small `a ≤ 1/2` (R1d/R1e, wDH),
window `1/2 ≤ a ≤ 10` (Route A-2D certificate, wDG run 8: .oma/scratch/wDG/r8/final_cert.json),
large `a ≥ 10` (by hand, wDG run 8 N27 after wDH6.1/7.2d), and evenness in `ξ`.
-/

namespace WDG234LC

/-- actual outer profile `g(t) = (√(1+a²) − √(a²+t²)) (1 + a²/(2 m (a²+t²)))` -/
noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

/-- `F(t) = (1 − (m/(m+1)) t) g(t)²` -/
noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

/-- cosine form of Lemma C at one `(m, a, ξ)` -/
def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t)

/-- LEMMA C (τ → 0), outer regime `a·m ≥ L0(m)`, every real `ξ` -/
def LemmaC : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ

/-- END 1 piece: `0 ≤ ξ ≤ 157/50` (`< π`), every `a > 0` -/
def LemmaC_end1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 157 / 50 → LemmaCcos m a ξ

/-- small-`a` piece (wDH R1d/R1e + corner): `0 < a ≤ 1/2`, outer regime, `ξ ≥ 157/50` -/
def LemmaC_small : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- WINDOW piece (wDG run 8, Route A-2D certificate): `1/2 ≤ a ≤ 10`, `ξ ≥ 157/50` -/
def LemmaC_window : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 10 → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- large-`a` piece (by hand, dossier wDG N27): `a ≥ 10`, `ξ ≥ 157/50` -/
def LemmaC_large : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 10 ≤ a → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- evenness in `ξ` -/
theorem lemmaCcos_neg (m : ℕ) (a ξ : ℝ) : LemmaCcos m a (-ξ) ↔ LemmaCcos m a ξ := by
  unfold LemmaCcos
  have h : (fun t => Fprof m a t * Real.cos (-ξ * t)) = (fun t => Fprof m a t * Real.cos (ξ * t)) := by
    funext t; rw [neg_mul, Real.cos_neg]
  rw [h]

/-- GLUE: the four pieces give Lemma C -/
theorem lemmaC_of_split (h1 : LemmaC_end1) (h2 : LemmaC_small) (h3 : LemmaC_window)
    (h4 : LemmaC_large) : LemmaC := by
  intro m hm a ha hL ξ
  have key : ∀ x : ℝ, 0 ≤ x → LemmaCcos m a x := by
    intro x hx
    rcases le_or_gt x (157 / 50) with hx1 | hx1
    · exact h1 m hm a ha x hx hx1
    · rcases le_or_gt a (1 / 2) with ha1 | ha1
      · exact h2 m hm a ha ha1 hL x hx1.le
      · rcases le_or_gt a 10 with ha2 | ha2
        · exact h3 m hm a ha1.le ha2 x hx1.le
        · exact h4 m hm a ha2.le x hx1.le
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact key ξ hξ
  · have := key (-ξ) (by linarith)
    exact (lemmaCcos_neg m a ξ).mp this

/-! ## END 1, proved: `0 ≤ ξ ≤ 157/50 (< π)` (universal END 1, wDH5.24): `F ≥ 0` decreasing on `[0,1]` ⇒
`∫₀¹ F cos ξt ≥ ∫₀¹ F cos πt = ∫₀^{1/2} (F t − F (1−t)) cos πt ≥ 0`. -/

lemma gprof_anti {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := by
  unfold gprof
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : s ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hU1 : Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (a ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hU2 : Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hUu : 0 ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) := by linarith
  have hUle : Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2) := by
    linarith
  have hs0 : 0 < a ^ 2 + s ^ 2 := by positivity
  have hVle : a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) ≤ a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + s ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hVu : 0 ≤ 1 + a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) := by positivity
  refine ⟨mul_nonneg hUu hVu, ?_⟩
  apply mul_le_mul hUle (by linarith) hVu (by linarith)

lemma Fprof_anti {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ Fprof m a u ∧ Fprof m a u ≤ Fprof m a s := by
  unfold Fprof
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 ≤ (m:ℝ) / ((m:ℝ) + 1) := by positivity
  have hb1 : (m:ℝ) / ((m:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1u : 0 ≤ 1 - (m:ℝ) / ((m:ℝ) + 1) * u := by nlinarith
  have h1le : 1 - (m:ℝ) / ((m:ℝ) + 1) * u ≤ 1 - (m:ℝ) / ((m:ℝ) + 1) * s := by nlinarith
  obtain ⟨hg0, hgle⟩ := gprof_anti hm ha hs hsu hu
  have hsq : gprof m a u ^ 2 ≤ gprof m a s ^ 2 := pow_le_pow_left₀ hg0 hgle 2
  refine ⟨mul_nonneg h1u (sq_nonneg _), ?_⟩
  exact mul_le_mul h1le hsq (sq_nonneg _) (by linarith)

lemma Fprof_cont {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) : Continuous (fun t => Fprof m a t) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hden : ∀ t : ℝ, 2 * (m:ℝ) * (a ^ 2 + t ^ 2) ≠ 0 := fun t => by positivity
  unfold Fprof gprof
  refine Continuous.mul (by fun_prop) (Continuous.pow (Continuous.mul (by fun_prop)
    (Continuous.add continuous_const (Continuous.div continuous_const (by fun_prop) hden))) 2)

theorem lemmaC_end1_proof : LemmaC_end1 := by
  intro m hm a ha ξ hξ0 hξ
  have hm0 : 0 < m := by omega
  have hpi : (157 / 50 : ℝ) < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hξpi : ξ ≤ Real.pi := by linarith
  have hc := Fprof_cont hm0 ha
  set F : ℝ → ℝ := fun t => Fprof m a t with hFdef
  have hint : ∀ (c x y : ℝ), IntervalIntegrable (fun t => F t * Real.cos (c * t)) MeasureTheory.volume x y :=
    fun c x y => (hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable x y
  have hF0 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t := fun t ht => (Fprof_anti hm0 ha ht.1 le_rfl ht.2).1
  -- step 1: cos(ξ t) ≥ cos(π t) on [0,1]
  have step1 : ∫ t in (0:ℝ)..1, F t * Real.cos (Real.pi * t) ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hint _ _ _) (hint _ _ _)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hF0 t ht)
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg hξ0 ht.1
    · nlinarith [ht.2, Real.pi_pos]
    · nlinarith [ht.1]
  -- step 2: reflection t ↦ 1 − t
  set G : ℝ → ℝ := fun t => F t * Real.cos (Real.pi * t) with hGdef
  have hGc : Continuous G := hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ t in (0:ℝ)..1, G t = (∫ t in (0:ℝ)..(1/2), G t) + ∫ t in (1/2:ℝ)..1, G t :=
    (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)).symm
  have hrefl : ∫ t in (1/2:ℝ)..1, G t = ∫ t in (0:ℝ)..(1/2), G (1 - t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => G t) (1:ℝ)]
    norm_num
  have hsum : (∫ t in (0:ℝ)..(1/2), G t) + ∫ t in (0:ℝ)..(1/2), G (1 - t)
      = ∫ t in (0:ℝ)..(1/2), (G t + G (1 - t)) :=
    (intervalIntegral.integral_add (hGc.intervalIntegrable _ _)
      ((hGc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
  have step2 : 0 ≤ ∫ t in (0:ℝ)..1, G t := by
    rw [hsplit, hrefl, hsum]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hrw : G t + G (1 - t) = (F t - F (1 - t)) * Real.cos (Real.pi * t) := by
      simp only [hGdef]
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub]
      ring
    rw [hrw]
    apply mul_nonneg
    · have := (Fprof_anti (s := t) (u := 1 - t) hm0 ha ht.1 (by linarith [ht.2]) (by linarith [ht.1])).2
      linarith
    · apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  unfold LemmaCcos
  exact le_trans step2 step1

end WDG234LC

/-! Read-only copy of wDG LemmaC_large (.oma/scratch/wDG/r10/lean/LargeFull.lean l.167–993). -/

/-! wDG run 8 (dossier N27 (iii)): trig-free main term of LemmaC_large.
For 0 ≤ y ≤ 50/157 (y = 1/ξ, ξ ≥ 157/50), c² + s² = 1 (c = cos ξ, s = sin ξ) and 0 ≤ δ ≤ 1/31:
I(F_∞ + δ P_t) = A + B c + C s ≥ 3/50 (closed forms of ξ²∫ F_∞ cos ξt, ξ²∫ P_t cos ξt, sympy-verified). -/

namespace WDG234LA

lemma bern0 (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 50 / 157) :
    0 < (120*y^4 + 12*y^2 + 1 - 3 / 50) ^ 2 - (-120*y^4 + 24*y^2) ^ 2 - (-96*y^3) ^ 2 := by
  set u : ℝ := 157 / 50 * y with hu
  set v : ℝ := 1 - u with hv
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have hy' : y = 50 / 157 * u := by rw [hu]; ring
  have key : (120*y^4 + 12*y^2 + 1 - 3 / 50) ^ 2 - (-120*y^4 + 24*y^2) ^ 2 - (-96*y^3) ^ 2 = (16756939016670841/37440179578622500) + ((6530081463600/14976071831449) * u ^ 0 * v ^ 6 + (39180488781600/14976071831449) * u ^ 1 * v ^ 5 + (132218350490400/14976071831449) * u ^ 2 * v ^ 4 + (267670143417600/14976071831449) * u ^ 3 * v ^ 3 + (271756783172400/14976071831449) * u ^ 4 * v ^ 2 + (112654582927200/14976071831449) * u ^ 5 * v ^ 1 + (0) * u ^ 6 * v ^ 0) := by
    rw [hv, hy']; ring
  rw [key]
  have hpos : 0 ≤ (6530081463600/14976071831449) * u ^ 0 * v ^ 6 + (39180488781600/14976071831449) * u ^ 1 * v ^ 5 + (132218350490400/14976071831449) * u ^ 2 * v ^ 4 + (267670143417600/14976071831449) * u ^ 3 * v ^ 3 + (271756783172400/14976071831449) * u ^ 4 * v ^ 2 + (112654582927200/14976071831449) * u ^ 5 * v ^ 1 + (0) * u ^ 6 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 16756939016670841/37440179578622500 := by norm_num
  linarith

lemma main0 (y c s : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 50 / 157) (hcs : c ^ 2 + s ^ 2 = 1) :
    3 / 50 ≤ (120*y^4 + 12*y^2 + 1) + (-120*y^4 + 24*y^2) * c + (-96*y^3) * s := by
  have hP := bern0 y hy0 hy
  have hA : 0 ≤ 120*y^4 + 12*y^2 + 1 - 3 / 50 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hCS : ((-120*y^4 + 24*y^2) * c + (-96*y^3) * s) ^ 2 ≤ (-120*y^4 + 24*y^2) ^ 2 + (-96*y^3) ^ 2 := by
    have e : ((-120*y^4 + 24*y^2) * c + (-96*y^3) * s) ^ 2 = ((-120*y^4 + 24*y^2) ^ 2 + (-96*y^3) ^ 2) * (c ^ 2 + s ^ 2) - ((-120*y^4 + 24*y^2) * s - (-96*y^3) * c) ^ 2 := by ring
    rw [e, hcs]; nlinarith [sq_nonneg ((-120*y^4 + 24*y^2) * s - (-96*y^3) * c)]
  have hlt : ((-120*y^4 + 24*y^2) * c + (-96*y^3) * s) ^ 2 < (120*y^4 + 12*y^2 + 1 - 3 / 50) ^ 2 := by linarith
  have habs := abs_lt_of_sq_lt_sq hlt hA
  linarith [neg_abs_le ((-120*y^4 + 24*y^2) * c + (-96*y^3) * s)]

lemma bern1 (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 50 / 157) :
    0 < (3600*y^4/31 + 360*y^2/31 + 30/31 - 3 / 50) ^ 2 - (-3600*y^4/31 + 696*y^2/31) ^ 2 - (-2856*y^3/31 - 8*y/31) ^ 2 := by
  set u : ℝ := 157 / 50 * y with hu
  set v : ℝ := 1 - u with hv
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have hy' : y = 50 / 157 * u := by rw [hu]; ring
  have key : (3600*y^4/31 + 360*y^2/31 + 30/31 - 3 / 50) ^ 2 - (-3600*y^4/31 + 696*y^2/31) ^ 2 - (-2856*y^3/31 - 8*y/31) ^ 2 = (8497960537286181401/35980012575056222500) + ((8459762035108000/14392005030022489) * u ^ 0 * v ^ 6 + (50758572210648000/14392005030022489) * u ^ 1 * v ^ 5 + (157574016591512000/14392005030022489) * u ^ 2 * v ^ 4 + (291905584961728000/14392005030022489) * u ^ 3 * v ^ 3 + (280473598815972000/14392005030022489) * u ^ 4 * v ^ 2 + (112492220270216000/14392005030022489) * u ^ 5 * v ^ 1 + (0) * u ^ 6 * v ^ 0) := by
    rw [hv, hy']; ring
  rw [key]
  have hpos : 0 ≤ (8459762035108000/14392005030022489) * u ^ 0 * v ^ 6 + (50758572210648000/14392005030022489) * u ^ 1 * v ^ 5 + (157574016591512000/14392005030022489) * u ^ 2 * v ^ 4 + (291905584961728000/14392005030022489) * u ^ 3 * v ^ 3 + (280473598815972000/14392005030022489) * u ^ 4 * v ^ 2 + (112492220270216000/14392005030022489) * u ^ 5 * v ^ 1 + (0) * u ^ 6 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 8497960537286181401/35980012575056222500 := by norm_num
  linarith

lemma main1 (y c s : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 50 / 157) (hcs : c ^ 2 + s ^ 2 = 1) :
    3 / 50 ≤ (3600*y^4/31 + 360*y^2/31 + 30/31) + (-3600*y^4/31 + 696*y^2/31) * c + (-2856*y^3/31 - 8*y/31) * s := by
  have hP := bern1 y hy0 hy
  have hA : 0 ≤ 3600*y^4/31 + 360*y^2/31 + 30/31 - 3 / 50 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hCS : ((-3600*y^4/31 + 696*y^2/31) * c + (-2856*y^3/31 - 8*y/31) * s) ^ 2 ≤ (-3600*y^4/31 + 696*y^2/31) ^ 2 + (-2856*y^3/31 - 8*y/31) ^ 2 := by
    have e : ((-3600*y^4/31 + 696*y^2/31) * c + (-2856*y^3/31 - 8*y/31) * s) ^ 2 = ((-3600*y^4/31 + 696*y^2/31) ^ 2 + (-2856*y^3/31 - 8*y/31) ^ 2) * (c ^ 2 + s ^ 2) - ((-3600*y^4/31 + 696*y^2/31) * s - (-2856*y^3/31 - 8*y/31) * c) ^ 2 := by ring
    rw [e, hcs]; nlinarith [sq_nonneg ((-3600*y^4/31 + 696*y^2/31) * s - (-2856*y^3/31 - 8*y/31) * c)]
  have hlt : ((-3600*y^4/31 + 696*y^2/31) * c + (-2856*y^3/31 - 8*y/31) * s) ^ 2 < (3600*y^4/31 + 360*y^2/31 + 30/31 - 3 / 50) ^ 2 := by linarith
  have habs := abs_lt_of_sq_lt_sq hlt hA
  linarith [neg_abs_le ((-3600*y^4/31 + 696*y^2/31) * c + (-2856*y^3/31 - 8*y/31) * s)]

/-- all `0 ≤ δ ≤ 1/31` (the expression is affine in `δ`) -/
lemma main_delta (y c s δ : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 50 / 157) (hcs : c ^ 2 + s ^ 2 = 1)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 31) :
    3 / 50 ≤ (1 + 12 * y ^ 2 + 120 * y ^ 4) + (24 * y ^ 2 - 120 * y ^ 4) * c + (-96 * y ^ 3) * s +
      δ * (-(1 + 12 * y ^ 2 + 120 * y ^ 4) + (120 * y ^ 4 - 48 * y ^ 2) * c + (-8 * y + 120 * y ^ 3) * s) := by
  have h0 := main0 y c s hy0 hy hcs
  have h1 := main1 y c s hy0 hy hcs
  have ha : 0 ≤ 1 - 31 * δ := by linarith
  have hb : 0 ≤ 31 * δ := by linarith
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h0), mul_nonneg hb (sub_nonneg.mpr h1)]

end WDG234LA

/-! ## LemmaC_large (a ≥ 10) in Lean — wDG run 10 (dossier N27 with the run-9 pointwise design).
`F = K·(W − H)`, `K = ((2m+1)/(2m))²/(4a²)`, `W = (1 − βt)(1 − t²)²`, `H = W·D`, `D = 1 − (1 − ψ)(1 − η)²`,
`ψ = 1 − 4a²/(c+R)²`, `η = t²/((2m+1)(a²+t²))`.  `ξ²∫₀¹ W cos ξt` in closed form (≥ 3/50 by `WDG234LA.main_delta`);
`ξ²∫₀¹ H cos ξt = −H'(0) − ∫₀¹ H'' cos ξt` (two integrations by parts as one FTC); `a²|H'(0)| ≤ 1/2`,
`a²|H''| ≤ 27/5` pointwise on `[0,1]`; `(1/2 + 27/5)/100 < 3/50`. -/

namespace WDG234LC

/-! ### square roots -/

noncomputable def Rf (a t : ℝ) : ℝ := Real.sqrt (a ^ 2 + t ^ 2)
noncomputable def cA (a : ℝ) : ℝ := Real.sqrt (1 + a ^ 2)

lemma Rf_sq (a t : ℝ) : Rf a t ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
lemma cA_sq (a : ℝ) : cA a ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
lemma Rf_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rf a t := Real.sqrt_pos.2 (by positivity)
lemma cA_pos (a : ℝ) : 0 < cA a := Real.sqrt_pos.2 (by positivity)

lemma Rf_ge {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : a ≤ Rf a t := by
  have h : Real.sqrt (a ^ 2) ≤ Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  rw [Real.sqrt_sq ha] at h
  exact h

lemma cA_ge {a : ℝ} (ha : 0 ≤ a) : a ≤ cA a := by
  have h : Real.sqrt (a ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_sq ha] at h
  exact h

lemma cont_Rf (a : ℝ) : Continuous (Rf a) :=
  Real.continuous_sqrt.comp (by fun_prop : Continuous fun t : ℝ => a ^ 2 + t ^ 2)

/-! ### derivatives -/

lemma hd_sq {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => f t ^ 2) (2 * f t * f') t := by
  refine (hf.fun_pow 2).congr_deriv ?_
  norm_num

lemma hd_cube {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => f t ^ 3) (3 * f t ^ 2 * f') t := by
  refine (hf.fun_pow 3).congr_deriv ?_
  norm_num

lemma hd_tsq (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

lemma hasDerivAt_Rf {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (Rf a) (t / Rf a t) t := by
  have hp : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t => a ^ 2 + t ^ 2) (2 * t) t := (hd_tsq t).const_add (a ^ 2)
  have h2 := h1.sqrt hp
  have hR : Real.sqrt (a ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold Rf
  refine h2.congr_deriv ?_
  field_simp <;> ring

noncomputable def ps (a t : ℝ) : ℝ := 1 - 4 * a ^ 2 / (cA a + Rf a t) ^ 2
noncomputable def ps1 (a t : ℝ) : ℝ := 8 * a ^ 2 * t / (Rf a t * (cA a + Rf a t) ^ 3)
noncomputable def ps2 (a t : ℝ) : ℝ :=
  8 * a ^ 2 * (1 / (Rf a t * (cA a + Rf a t) ^ 3) - t ^ 2 / (Rf a t ^ 3 * (cA a + Rf a t) ^ 3)
    - 3 * t ^ 2 / (Rf a t ^ 2 * (cA a + Rf a t) ^ 4))

lemma hasDerivAt_ps {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (ps a) (ps1 a t) t := by
  have hR0 : Rf a t ≠ 0 := (Rf_pos ha t).ne'
  have hS0 : cA a + Rf a t ≠ 0 := (add_pos (cA_pos a) (Rf_pos ha t)).ne'
  have hS := hd_sq ((hasDerivAt_Rf ha t).const_add (cA a))
  have h := ((hasDerivAt_const t (4 * a ^ 2)).fun_div hS (pow_ne_zero 2 hS0)).const_sub 1
  unfold ps
  refine h.congr_deriv ?_
  unfold ps1
  field_simp <;> ring

lemma hasDerivAt_ps1 {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (ps1 a) (ps2 a t) t := by
  have hR0 : Rf a t ≠ 0 := (Rf_pos ha t).ne'
  have hS0 : cA a + Rf a t ≠ 0 := (add_pos (cA_pos a) (Rf_pos ha t)).ne'
  have hn : HasDerivAt (fun t => 8 * a ^ 2 * t) (8 * a ^ 2 * 1) t := (hasDerivAt_id t).const_mul (8 * a ^ 2)
  have hd := (hasDerivAt_Rf ha t).fun_mul (hd_cube ((hasDerivAt_Rf ha t).const_add (cA a)))
  have h := hn.fun_div hd (mul_ne_zero hR0 (pow_ne_zero 3 hS0))
  unfold ps1
  refine h.congr_deriv ?_
  unfold ps2
  field_simp <;> ring

noncomputable def et (k a t : ℝ) : ℝ := t ^ 2 / (k * (a ^ 2 + t ^ 2))
noncomputable def et1 (k a t : ℝ) : ℝ := 2 * a ^ 2 * t / (k * (a ^ 2 + t ^ 2) ^ 2)
noncomputable def et2 (k a t : ℝ) : ℝ := 2 * a ^ 2 * (a ^ 2 - 3 * t ^ 2) / (k * (a ^ 2 + t ^ 2) ^ 3)

lemma hasDerivAt_et {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (t : ℝ) : HasDerivAt (et k a) (et1 k a t) t := by
  have hX : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hd : HasDerivAt (fun t => k * (a ^ 2 + t ^ 2)) (k * (2 * t)) t :=
    ((hd_tsq t).const_add (a ^ 2)).const_mul k
  have h := (hd_tsq t).fun_div hd (mul_ne_zero hk0 hX)
  unfold et
  refine h.congr_deriv ?_
  unfold et1
  field_simp <;> ring

lemma hasDerivAt_et1 {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (t : ℝ) : HasDerivAt (et1 k a) (et2 k a t) t := by
  have hX : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hn : HasDerivAt (fun t => 2 * a ^ 2 * t) (2 * a ^ 2 * 1) t := (hasDerivAt_id t).const_mul (2 * a ^ 2)
  have hd : HasDerivAt (fun t => k * (a ^ 2 + t ^ 2) ^ 2) (k * (2 * (a ^ 2 + t ^ 2) * (2 * t))) t :=
    (hd_sq ((hd_tsq t).const_add (a ^ 2))).const_mul k
  have h := hn.fun_div hd (mul_ne_zero hk0 (pow_ne_zero 2 hX))
  unfold et1
  refine h.congr_deriv ?_
  unfold et2
  field_simp <;> ring

def Wf (b t : ℝ) : ℝ := (1 - b * t) * (1 - t ^ 2) ^ 2
def Wf1 (b t : ℝ) : ℝ := -b * (1 - t ^ 2) ^ 2 - 4 * t * (1 - b * t) * (1 - t ^ 2)
def Wf2 (b t : ℝ) : ℝ := 8 * b * t * (1 - t ^ 2) - 4 * (1 - b * t) * (1 - t ^ 2) + 8 * t ^ 2 * (1 - b * t)

lemma hasDerivAt_Wf (b t : ℝ) : HasDerivAt (Wf b) (Wf1 b t) t := by
  have h1 : HasDerivAt (fun t => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id t).const_mul b).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := (hd_tsq t).const_sub 1
  have h := h1.fun_mul (hd_sq h2)
  unfold Wf
  refine h.congr_deriv ?_
  unfold Wf1
  ring

lemma hasDerivAt_Wf1 (b t : ℝ) : HasDerivAt (Wf1 b) (Wf2 b t) t := by
  have h1 : HasDerivAt (fun t => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id t).const_mul b).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := (hd_tsq t).const_sub 1
  have h4 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) t := (hasDerivAt_id t).const_mul 4
  have hA := (hd_sq h2).const_mul (-b)
  have hB := (h4.fun_mul h1).fun_mul h2
  have h := hA.fun_sub hB
  unfold Wf1
  refine h.congr_deriv ?_
  unfold Wf2
  ring

/-! ### generic `D`-chain -/

def Dg (p e : ℝ) : ℝ := 1 - (1 - p) * (1 - e) ^ 2
def D1g (p p1 e e1 : ℝ) : ℝ := p1 * (1 - e) ^ 2 + 2 * (1 - p) * (1 - e) * e1
def D2g (p p1 p2 e e1 e2 : ℝ) : ℝ :=
  p2 * (1 - e) ^ 2 - 4 * p1 * (1 - e) * e1 - 2 * (1 - p) * e1 ^ 2 + 2 * (1 - p) * (1 - e) * e2

lemma hasDerivAt_Dg {p e : ℝ → ℝ} {p' e' t : ℝ} (hp : HasDerivAt p p' t) (he : HasDerivAt e e' t) :
    HasDerivAt (fun t => Dg (p t) (e t)) (D1g (p t) p' (e t) e') t := by
  have h1 : HasDerivAt (fun t => 1 - p t) (-p') t := hp.const_sub 1
  have h2 : HasDerivAt (fun t => 1 - e t) (-e') t := he.const_sub 1
  have h := (h1.fun_mul (hd_sq h2)).const_sub 1
  unfold Dg
  refine h.congr_deriv ?_
  unfold D1g
  ring

lemma hasDerivAt_D1g {p p1 e e1 : ℝ → ℝ} {p2 e2 t : ℝ} (hp : HasDerivAt p (p1 t) t) (hp1 : HasDerivAt p1 p2 t)
    (he : HasDerivAt e (e1 t) t) (he1 : HasDerivAt e1 e2 t) :
    HasDerivAt (fun t => D1g (p t) (p1 t) (e t) (e1 t)) (D2g (p t) (p1 t) p2 (e t) (e1 t) e2) t := by
  have h2 : HasDerivAt (fun t => 1 - e t) (-e1 t) t := he.const_sub 1
  have hq : HasDerivAt (fun t => 1 - p t) (-p1 t) t := hp.const_sub 1
  have hA := hp1.fun_mul (hd_sq h2)
  have hB := ((hq.const_mul 2).fun_mul h2).fun_mul he1
  have h := hA.fun_add hB
  unfold D1g
  refine h.congr_deriv ?_
  unfold D2g
  ring

/-! ### `H = W·D` and its derivatives -/

noncomputable def Hf (k b a t : ℝ) : ℝ := Wf b t * Dg (ps a t) (et k a t)
noncomputable def Hf1 (k b a t : ℝ) : ℝ :=
  Wf1 b t * Dg (ps a t) (et k a t) + Wf b t * D1g (ps a t) (ps1 a t) (et k a t) (et1 k a t)
noncomputable def Hf2 (k b a t : ℝ) : ℝ :=
  Wf2 b t * Dg (ps a t) (et k a t) + 2 * Wf1 b t * D1g (ps a t) (ps1 a t) (et k a t) (et1 k a t)
    + Wf b t * D2g (ps a t) (ps1 a t) (ps2 a t) (et k a t) (et1 k a t) (et2 k a t)

lemma hasDerivAt_Hf {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (b t : ℝ) : HasDerivAt (Hf k b a) (Hf1 k b a t) t := by
  have hD := hasDerivAt_Dg (hasDerivAt_ps ha t) (hasDerivAt_et hk ha t)
  have h := (hasDerivAt_Wf b t).fun_mul hD
  unfold Hf
  refine h.congr_deriv ?_
  unfold Hf1
  ring

lemma hasDerivAt_Hf1 {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (b t : ℝ) : HasDerivAt (Hf1 k b a) (Hf2 k b a t) t := by
  have hD := hasDerivAt_Dg (hasDerivAt_ps ha t) (hasDerivAt_et hk ha t)
  have hD1 := hasDerivAt_D1g (p := ps a) (p1 := ps1 a) (e := et k a) (e1 := et1 k a)
    (hasDerivAt_ps ha t) (hasDerivAt_ps1 ha t) (hasDerivAt_et hk ha t) (hasDerivAt_et1 hk ha t)
  have h := ((hasDerivAt_Wf1 b t).fun_mul hD).fun_add ((hasDerivAt_Wf b t).fun_mul hD1)
  unfold Hf1
  refine h.congr_deriv ?_
  unfold Hf2
  ring

lemma cont_ps2 {a : ℝ} (ha : 0 < a) : Continuous (ps2 a) := by
  have hR := cont_Rf a
  have hR0 : ∀ t, Rf a t ≠ 0 := fun t => (Rf_pos ha t).ne'
  have hS0 : ∀ t, cA a + Rf a t ≠ 0 := fun t => (add_pos (cA_pos a) (Rf_pos ha t)).ne'
  have hS : Continuous (fun t => cA a + Rf a t) := continuous_const.add hR
  have c1 : Continuous (fun t => 1 / (Rf a t * (cA a + Rf a t) ^ 3)) :=
    Continuous.div₀ continuous_const (hR.mul (hS.pow 3)) (fun t => mul_ne_zero (hR0 t) (pow_ne_zero 3 (hS0 t)))
  have c2 : Continuous (fun t => t ^ 2 / (Rf a t ^ 3 * (cA a + Rf a t) ^ 3)) :=
    Continuous.div₀ (continuous_pow 2) ((hR.pow 3).mul (hS.pow 3))
      (fun t => mul_ne_zero (pow_ne_zero 3 (hR0 t)) (pow_ne_zero 3 (hS0 t)))
  have c3 : Continuous (fun t => 3 * t ^ 2 / (Rf a t ^ 2 * (cA a + Rf a t) ^ 4)) :=
    Continuous.div₀ (continuous_const.mul (continuous_pow 2)) ((hR.pow 2).mul (hS.pow 4))
      (fun t => mul_ne_zero (pow_ne_zero 2 (hR0 t)) (pow_ne_zero 4 (hS0 t)))
  exact continuous_const.mul ((c1.sub c2).sub c3)

lemma cont_et2 {k a : ℝ} (hk : 0 < k) (ha : 0 < a) : Continuous (et2 k a) := by
  have h : ∀ t : ℝ, k * (a ^ 2 + t ^ 2) ^ 3 ≠ 0 := fun t => by positivity
  unfold et2
  exact Continuous.div₀ (by fun_prop) (by fun_prop) h

lemma cont_Hf2 {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (b : ℝ) : Continuous (Hf2 k b a) := by
  have c1 : Continuous (ps a) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_ps ha t).continuousAt
  have c2 : Continuous (ps1 a) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_ps1 ha t).continuousAt
  have c3 : Continuous (ps2 a) := cont_ps2 ha
  have c4 : Continuous (et k a) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_et hk ha t).continuousAt
  have c5 : Continuous (et1 k a) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_et1 hk ha t).continuousAt
  have c6 : Continuous (et2 k a) := cont_et2 hk ha
  unfold Hf2 Dg D1g D2g Wf Wf1 Wf2
  fun_prop

lemma Hf_one (k b a : ℝ) : Hf k b a 1 = 0 := by simp [Hf, Wf]
lemma Hf1_one (k b a : ℝ) : Hf1 k b a 1 = 0 := by simp [Hf1, Wf, Wf1]

lemma Hf1_zero (k b a : ℝ) : Hf1 k b a 0 = -b * ps a 0 := by
  simp only [Hf1, Wf1, Wf, Dg, D1g, ps1, et1, et]
  norm_num

/-! ### the cosine transform: two integrations by parts as one FTC -/

lemma ibp_cos2 (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hc2 : Continuous f2) (h1 : f 1 = 0) (h1' : f1 1 = 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t) = -(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t => f t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hcf.mul hcc).intervalIntegrable 0 1
  have hi2' : IntervalIntegrable (fun t => f2 t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hc2.mul hcc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f2 t * Real.cos (ξ * t) / ξ ^ 2) MeasureTheory.volume 0 1 :=
    ((hc2.mul hcc).div_const _).intervalIntegrable 0 1
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => f t * Real.sin (ξ * t) / ξ + f1 t * Real.cos (ξ * t) / ξ ^ 2)
      (f t * Real.cos (ξ * t) + f2 t * Real.cos (ξ * t) / ξ ^ 2) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).fun_mul hs).div_const ξ).fun_add (((hf1 t).fun_mul hc).div_const (ξ ^ 2))
    refine h.congr_deriv ?_
    field_simp <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hFTC
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

/-! ### closed form of `ξ²∫₀¹ W cos ξt` -/

lemma hasDerivAt_poly5 (c0 c1 c2 c3 c4 c5 t : ℝ) :
    HasDerivAt (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5)
      (c1 * 1 + c2 * (2 * t) + c3 * (3 * t ^ 2) + c4 * (4 * t ^ 3) + c5 * (5 * t ^ 4)) t := by
  have h1 : HasDerivAt (fun t => c1 * t) (c1 * 1) t := (hasDerivAt_id t).const_mul c1
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := hd_tsq t
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  exact ((((h1.const_add c0).fun_add (h2.const_mul c2)).fun_add (h3.const_mul c3)).fun_add
    (h4.const_mul c4)).fun_add (h5.const_mul c5)

/-- the expression of `WDG234LA.main_delta` -/
noncomputable def mainE (y c s δ : ℝ) : ℝ :=
  (1 + 12 * y ^ 2 + 120 * y ^ 4) + (24 * y ^ 2 - 120 * y ^ 4) * c + (-96 * y ^ 3) * s +
      δ * (-(1 + 12 * y ^ 2 + 120 * y ^ 4) + (120 * y ^ 4 - 48 * y ^ 2) * c + (-8 * y + 120 * y ^ 3) * s)

lemma W_cos {ξ : ℝ} (hξ : ξ ≠ 0) (b : ℝ) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, Wf b t * Real.cos (ξ * t) = mainE ξ⁻¹ (Real.cos ξ) (Real.sin ξ) (1 - b) := by
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => ((24*ξ⁻¹^5 + 4*ξ⁻¹^3 + ξ⁻¹) + (120*(1 - b)*ξ⁻¹^5 + 12*(1 - b)*ξ⁻¹^3 + (1 - b)*ξ⁻¹ - 120*ξ⁻¹^5 - 12*ξ⁻¹^3 - ξ⁻¹) * t + (-12*ξ⁻¹^3 - 2*ξ⁻¹) * t ^ 2 + (-20*(1 - b)*ξ⁻¹^3 - 2*(1 - b)*ξ⁻¹ + 20*ξ⁻¹^3 + 2*ξ⁻¹) * t ^ 3 + (ξ⁻¹) * t ^ 4 + ((1 - b)*ξ⁻¹ - ξ⁻¹) * t ^ 5) * Real.sin (ξ * t) + ((120*(1 - b)*ξ⁻¹^6 + 12*(1 - b)*ξ⁻¹^4 + (1 - b)*ξ⁻¹^2 - 120*ξ⁻¹^6 - 12*ξ⁻¹^4 - ξ⁻¹^2) + (-24*ξ⁻¹^4 - 4*ξ⁻¹^2) * t + (-60*(1 - b)*ξ⁻¹^4 - 6*(1 - b)*ξ⁻¹^2 + 60*ξ⁻¹^4 + 6*ξ⁻¹^2) * t ^ 2 + (4*ξ⁻¹^2) * t ^ 3 + (5*(1 - b)*ξ⁻¹^2 - 5*ξ⁻¹^2) * t ^ 4 + (0) * t ^ 5) * Real.cos (ξ * t))
      (Wf b t * Real.cos (ξ * t)) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := ((hasDerivAt_poly5 (24*ξ⁻¹^5 + 4*ξ⁻¹^3 + ξ⁻¹) (120*(1 - b)*ξ⁻¹^5 + 12*(1 - b)*ξ⁻¹^3 + (1 - b)*ξ⁻¹ - 120*ξ⁻¹^5 - 12*ξ⁻¹^3 - ξ⁻¹) (-12*ξ⁻¹^3 - 2*ξ⁻¹) (-20*(1 - b)*ξ⁻¹^3 - 2*(1 - b)*ξ⁻¹ + 20*ξ⁻¹^3 + 2*ξ⁻¹) (ξ⁻¹) ((1 - b)*ξ⁻¹ - ξ⁻¹) t).fun_mul hs).fun_add ((hasDerivAt_poly5 (120*(1 - b)*ξ⁻¹^6 + 12*(1 - b)*ξ⁻¹^4 + (1 - b)*ξ⁻¹^2 - 120*ξ⁻¹^6 - 12*ξ⁻¹^4 - ξ⁻¹^2) (-24*ξ⁻¹^4 - 4*ξ⁻¹^2) (-60*(1 - b)*ξ⁻¹^4 - 6*(1 - b)*ξ⁻¹^2 + 60*ξ⁻¹^4 + 6*ξ⁻¹^2) (4*ξ⁻¹^2) (5*(1 - b)*ξ⁻¹^2 - 5*ξ⁻¹^2) (0) t).fun_mul hc)
    refine h.congr_deriv ?_
    unfold Wf
    field_simp <;> ring
  have hint : IntervalIntegrable (fun t => Wf b t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold Wf
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
  unfold mainE
  field_simp <;> ring

/-! ### pointwise bounds on `[0,1]` (`a ≥ 10`, `k = 2m+1 ≥ 61`, `30/31 ≤ b ≤ 1`) -/

lemma ps_bd {a t : ℝ} (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ ps a t ∧ ps a t ≤ 1 ∧ a ^ 2 * ps a t ≤ (1 + t ^ 2) / 2 := by
  have ha0 : 0 < a := by linarith
  have hRa := Rf_ge ha0.le t
  have hca := cA_ge ha0.le
  have hR2 := Rf_sq a t
  have hc2 := cA_sq a
  have hR0 := Rf_pos ha0 t
  have hc0 := cA_pos a
  unfold ps
  generalize Rf a t = R at *
  generalize cA a = c at *
  have hS0 : c + R ≠ 0 := by positivity
  have hS : 0 < (c + R) ^ 2 := by positivity
  have hS4 : 4 * a ^ 2 ≤ (c + R) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c + R - 2 * a) (by linarith : (0:ℝ) ≤ c + R + 2 * a)]
  have hcR : 2 * c * R ≤ 1 + 2 * a ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (c - R)]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ha2 : 100 ≤ a ^ 2 := by nlinarith
  have hq : 1 + t ^ 2 ≤ 2 * a ^ 2 := by linarith
  have hexp : (c + R) ^ 2 = 1 + 2 * a ^ 2 + t ^ 2 + 2 * c * R := by rw [add_sq]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one₀ hS]; exact hS4
  · have : 0 ≤ 4 * a ^ 2 / (c + R) ^ 2 := by positivity
    linarith
  · have key : 2 * a ^ 2 * ((c + R) ^ 2 - 4 * a ^ 2) ≤ (1 + t ^ 2) * (c + R) ^ 2 := by
      rw [hexp]
      nlinarith [mul_nonneg (sub_nonneg.2 hcR) (sub_nonneg.2 hq), sq_nonneg (1 + t ^ 2)]
    have e : a ^ 2 * (1 - 4 * a ^ 2 / (c + R) ^ 2) = a ^ 2 * ((c + R) ^ 2 - 4 * a ^ 2) / (c + R) ^ 2 := by
      field_simp <;> ring
    rw [e, div_le_div_iff₀ hS (by norm_num)]
    nlinarith [key]

lemma ps1_bd {a t : ℝ} (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ ps1 a t ∧ a ^ 2 * ps1 a t ≤ t := by
  have ha0 : 0 < a := by linarith
  have hRa := Rf_ge ha0.le t
  have hca := cA_ge ha0.le
  have hR0 := Rf_pos ha0 t
  have hc0 := cA_pos a
  unfold ps1
  generalize Rf a t = R at *
  generalize cA a = c at *
  have hD : 0 < R * (c + R) ^ 3 := by positivity
  have hP : a * (2 * a) ^ 3 ≤ R * (c + R) ^ 3 :=
    mul_le_mul hRa (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) hR0.le
  constructor
  · positivity
  · rw [mul_div_assoc', div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left hP h0]

lemma ps2_bd {a t : ℝ} (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |a ^ 2 * ps2 a t| ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hRa := Rf_ge ha0.le t
  have hca := cA_ge ha0.le
  have hR0 := Rf_pos ha0 t
  have hc0 := cA_pos a
  have hR2 := Rf_sq a t
  unfold ps2
  generalize Rf a t = R at *
  generalize cA a = c at *
  have hRne : R ≠ 0 := hR0.ne'
  have hS0 : 0 < c + R := by linarith
  have hSne : c + R ≠ 0 := hS0.ne'
  have hsimp : 1 / (R * (c + R) ^ 3) - t ^ 2 / (R ^ 3 * (c + R) ^ 3) = (R ^ 2 - t ^ 2) / (R ^ 3 * (c + R) ^ 3) := by
    field_simp <;> ring
  have hR2' : R ^ 2 - t ^ 2 = a ^ 2 := by linarith
  rw [hsimp, hR2']
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ha2 : 100 ≤ a ^ 2 := by nlinarith
  have hX0 : 0 ≤ a ^ 2 / (R ^ 3 * (c + R) ^ 3) := by positivity
  have hY0 : 0 ≤ 3 * t ^ 2 / (R ^ 2 * (c + R) ^ 4) := by positivity
  have hX1 : 8 * a ^ 4 * (a ^ 2 / (R ^ 3 * (c + R) ^ 3)) ≤ 1 := by
    have hP : a ^ 3 * (2 * a) ^ 3 ≤ R ^ 3 * (c + R) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ ha0.le hRa 3) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
        (by positivity) (by positivity)
    rw [mul_div_assoc', div_le_one₀ (by positivity)]
    nlinarith [hP]
  have hY1 : 8 * a ^ 4 * (3 * t ^ 2 / (R ^ 2 * (c + R) ^ 4)) ≤ 1 := by
    have hP : a ^ 2 * (2 * a) ^ 4 ≤ R ^ 2 * (c + R) ^ 4 :=
      mul_le_mul (pow_le_pow_left₀ ha0.le hRa 2) (pow_le_pow_left₀ (by linarith) (by linarith) 4)
        (by positivity) (by positivity)
    rw [mul_div_assoc', div_le_one₀ (by positivity)]
    nlinarith [hP, mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ 24 * a ^ 4),
      mul_le_mul_of_nonneg_left ha2 (by positivity : (0:ℝ) ≤ a ^ 4), (by positivity : (0:ℝ) ≤ a ^ 4)]
  have e : a ^ 2 * (8 * a ^ 2 * (a ^ 2 / (R ^ 3 * (c + R) ^ 3) - 3 * t ^ 2 / (R ^ 2 * (c + R) ^ 4)))
      = 8 * a ^ 4 * (a ^ 2 / (R ^ 3 * (c + R) ^ 3)) - 8 * a ^ 4 * (3 * t ^ 2 / (R ^ 2 * (c + R) ^ 4)) := by
    ring
  rw [e, abs_le]
  have hA : 0 ≤ 8 * a ^ 4 * (a ^ 2 / (R ^ 3 * (c + R) ^ 3)) := mul_nonneg (by positivity) hX0
  have hB : 0 ≤ 8 * a ^ 4 * (3 * t ^ 2 / (R ^ 2 * (c + R) ^ 4)) := mul_nonneg (by positivity) hY0
  constructor <;> linarith

lemma et_bd {k a t : ℝ} (hk : 61 ≤ k) (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ et k a t ∧ et k a t ≤ 1 ∧ a ^ 2 * et k a t ≤ t ^ 2 / 61 := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hD : 0 < k * (a ^ 2 + t ^ 2) := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ha2 : 100 ≤ a ^ 2 := by nlinarith
  have hDa : 61 * a ^ 2 ≤ k * (a ^ 2 + t ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (by positivity : (0:ℝ) ≤ a ^ 2 + t ^ 2), sq_nonneg t]
  unfold et
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one₀ hD]; nlinarith
  · rw [mul_div_assoc', div_le_div_iff₀ hD (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hDa (sq_nonneg t)]

lemma et1_bd {k a t : ℝ} (hk : 61 ≤ k) (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ et1 k a t ∧ a ^ 2 * et1 k a t ≤ 2 * t / 61 := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hD : 0 < k * (a ^ 2 + t ^ 2) ^ 2 := by positivity
  have hDa : 61 * a ^ 4 ≤ k * (a ^ 2 + t ^ 2) ^ 2 := by
    have h2 : a ^ 4 ≤ (a ^ 2 + t ^ 2) ^ 2 := by
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg a) (sq_nonneg t), sq_nonneg (t ^ 2)]
    exact mul_le_mul hk h2 (by positivity) (by linarith)
  unfold et1
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_div_iff₀ hD (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hDa (by positivity : (0:ℝ) ≤ 2 * t)]

lemma et2_bd {k a t : ℝ} (hk : 61 ≤ k) (ha : 10 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |a ^ 2 * et2 k a t| ≤ 2 / 61 := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hD : 0 < k * (a ^ 2 + t ^ 2) ^ 3 := by positivity
  have hDa : 61 * a ^ 6 ≤ k * (a ^ 2 + t ^ 2) ^ 3 := by
    have h2 : (a ^ 2) ^ 3 ≤ (a ^ 2 + t ^ 2) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg a) (by nlinarith [sq_nonneg t]) 3
    have h3 : a ^ 6 ≤ (a ^ 2 + t ^ 2) ^ 3 := by nlinarith [h2]
    exact mul_le_mul hk h3 (by positivity) (by linarith)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ha2 : 100 ≤ a ^ 2 := by nlinarith
  unfold et2
  rw [abs_le, mul_div_assoc']
  constructor
  · rw [le_div_iff₀ hD]
    nlinarith [hDa, mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ a ^ 4),
      mul_le_mul_of_nonneg_left ha2 (by positivity : (0:ℝ) ≤ a ^ 4), (by positivity : (0:ℝ) ≤ a ^ 4)]
  · rw [div_le_iff₀ hD]
    nlinarith [hDa, mul_nonneg (by positivity : (0:ℝ) ≤ a ^ 4) (sq_nonneg t)]

lemma Dg_bd {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ Dg p e ∧ Dg p e ≤ p + 2 * e := by
  unfold Dg
  have h3 : (1 - e) ^ 2 ≤ 1 := by nlinarith
  have h4 := mul_le_mul (by linarith : 1 - p ≤ 1) h3 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sq_nonneg e), mul_nonneg hp0 he0]

lemma D1g_bd {p p1 e e1 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hq : 0 ≤ p1) (hf : 0 ≤ e1) : 0 ≤ D1g p p1 e e1 ∧ D1g p p1 e e1 ≤ p1 + 2 * e1 := by
  unfold D1g
  have h1 : 0 ≤ 1 - e := by linarith
  have h2 : 0 ≤ 1 - p := by linarith
  have h3 : (1 - e) ^ 2 ≤ 1 := by nlinarith
  have h4 : (1 - p) * (1 - e) ≤ 1 := by nlinarith
  have hA : 0 ≤ p1 * (1 - e) ^ 2 := mul_nonneg hq (sq_nonneg _)
  have hB : 0 ≤ 2 * (1 - p) * (1 - e) * e1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) h1) hf
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left h3 hq, mul_le_mul_of_nonneg_right h4 hf]

lemma D2g_bd {p p1 p2 e e1 e2 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hq : 0 ≤ p1) (hf : 0 ≤ e1) :
    |D2g p p1 p2 e e1 e2| ≤ |p2| + 4 * p1 * e1 + 2 * e1 ^ 2 + 2 * |e2| := by
  unfold D2g
  have h1 : 0 ≤ 1 - e := by linarith
  have h2 : 0 ≤ 1 - p := by linarith
  have h3 : (1 - e) ^ 2 ≤ 1 := by nlinarith
  have hw0 : 0 ≤ (1 - p) * (1 - e) := mul_nonneg h2 h1
  have hw1 : (1 - p) * (1 - e) ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self p2)) (sq_nonneg (1 - e)),
      mul_nonneg (abs_nonneg p2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 (neg_abs_le p2)) (sq_nonneg (1 - e)),
      mul_nonneg (mul_nonneg hq hf) h1, mul_nonneg (mul_nonneg hq hf) he0,
      mul_nonneg h2 (sq_nonneg e1), mul_nonneg hp0 (sq_nonneg e1),
      mul_nonneg hw0 (sub_nonneg.2 (le_abs_self e2)), mul_nonneg hw0 (sub_nonneg.2 (neg_abs_le e2)),
      mul_nonneg (sub_nonneg.2 hw1) (abs_nonneg e2)]

lemma Wf_bd {b t : ℝ} (hb0 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ Wf b t ∧ Wf b t ≤ (1 - 30 * t / 31) * (1 - t ^ 2) ^ 2 := by
  unfold Wf
  have hu : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_le_mul h1 h1 h0 zero_le_one]
  have hs : 0 ≤ 1 - b * t := by nlinarith [mul_le_mul_of_nonneg_right hb1 h0]
  have hqs : 1 - b * t ≤ 1 - 30 * t / 31 := by nlinarith [mul_le_mul_of_nonneg_right hb0 h0]
  exact ⟨mul_nonneg hs (sq_nonneg _), mul_le_mul_of_nonneg_right hqs (sq_nonneg _)⟩

lemma Wf1_bd {b t : ℝ} (hb0 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |Wf1 b t| ≤ (1 - t ^ 2) ^ 2 + 4 * t * (1 - 30 * t / 31) * (1 - t ^ 2) := by
  unfold Wf1
  have hu : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_le_mul h1 h1 h0 zero_le_one]
  have hs : 0 ≤ 1 - b * t := by nlinarith [mul_le_mul_of_nonneg_right hb1 h0]
  have hqs : 1 - b * t ≤ 1 - 30 * t / 31 := by nlinarith [mul_le_mul_of_nonneg_right hb0 h0]
  have hbb : 0 ≤ b := by linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sq_nonneg (1 - t ^ 2)),
    mul_nonneg (mul_nonneg h0 hu) (sub_nonneg.2 hqs), mul_nonneg hbb (sq_nonneg (1 - t ^ 2)),
    mul_nonneg (mul_nonneg h0 hs) hu, sq_nonneg (1 - t ^ 2), mul_nonneg (mul_nonneg h0 hu) (by linarith : (0:ℝ) ≤ 1 - 30 * t / 31)]

lemma Wf2_bd {b t : ℝ} (hb0 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |Wf2 b t| ≤ 8 * t * (1 - t ^ 2) + 4 * (1 - 30 * t / 31) * (1 - t ^ 2) + 8 * t ^ 2 * (1 - 30 * t / 31) := by
  unfold Wf2
  have hu : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_le_mul h1 h1 h0 zero_le_one]
  have hs : 0 ≤ 1 - b * t := by nlinarith [mul_le_mul_of_nonneg_right hb1 h0]
  have hqs : 1 - b * t ≤ 1 - 30 * t / 31 := by nlinarith [mul_le_mul_of_nonneg_right hb0 h0]
  have hq : 0 ≤ 1 - 30 * t / 31 := by linarith
  have hbb : 0 ≤ b := by linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hb1) h0) hu, mul_nonneg hq hu, mul_nonneg hs hu,
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hqs), mul_nonneg (mul_nonneg hbb h0) hu, mul_nonneg (sq_nonneg t) hs,
    mul_nonneg h0 hu, mul_nonneg (sq_nonneg t) hq, mul_nonneg hu (sub_nonneg.2 hqs)]

noncomputable def Mpoly (t : ℝ) : ℝ :=
  (8 * t * (1 - t ^ 2) + 4 * (1 - 30 * t / 31) * (1 - t ^ 2) + 8 * t ^ 2 * (1 - 30 * t / 31)) * ((1 + t ^ 2) / 2 + 2 * t ^ 2 / 61) + 2 * ((1 - t ^ 2) ^ 2 + 4 * t * (1 - 30 * t / 31) * (1 - t ^ 2)) * (65 * t / 61) + (1 - 30 * t / 31) * (1 - t ^ 2) ^ 2 * (1 + 4 / 61 + 1 / 50)

lemma Mpoly_le_0 (t : ℝ) (hl : 0 ≤ t) (hh : t ≤ 1/4) : Mpoly t ≤ 27 / 5 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 * (t - 0) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 - u := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have ht : t = 0 + u / 4 := by rw [hu]; ring
  have key : 27 / 5 - Mpoly t = (10763373/9681920) + ((58223583/48409600) * u ^ 0 * v ^ 5 + (50610911/9681920) * u ^ 1 * v ^ 4 + (199130107/24204800) * u ^ 2 * v ^ 3 + (134694731/24204800) * u ^ 3 * v ^ 2 + (13220461/9681920) * u ^ 4 * v ^ 1 + (0) * u ^ 5 * v ^ 0) := by
    rw [hv, ht]; unfold Mpoly; ring
  have hpos : 0 ≤ (58223583/48409600) * u ^ 0 * v ^ 5 + (50610911/9681920) * u ^ 1 * v ^ 4 + (199130107/24204800) * u ^ 2 * v ^ 3 + (134694731/24204800) * u ^ 3 * v ^ 2 + (13220461/9681920) * u ^ 4 * v ^ 1 + (0) * u ^ 5 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 10763373/9681920 := by norm_num
  linarith

lemma Mpoly_le_1 (t : ℝ) (hl : 1/4 ≤ t) (hh : t ≤ 1/2) : Mpoly t ≤ 27 / 5 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 * (t - 1/4) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 - u := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have ht : t = 1/4 + u / 4 := by rw [hu]; ring
  have key : 27 / 5 - Mpoly t = (95943/756400) + ((47676513/48409600) * u ^ 0 * v ^ 5 + (8614013/2420480) * u ^ 1 * v ^ 4 + (27167019/6051200) * u ^ 2 * v ^ 3 + (1693537/756400) * u ^ 3 * v ^ 2 + (987253/3025600) * u ^ 4 * v ^ 1 + (0) * u ^ 5 * v ^ 0) := by
    rw [hv, ht]; unfold Mpoly; ring
  have hpos : 0 ≤ (47676513/48409600) * u ^ 0 * v ^ 5 + (8614013/2420480) * u ^ 1 * v ^ 4 + (27167019/6051200) * u ^ 2 * v ^ 3 + (1693537/756400) * u ^ 3 * v ^ 2 + (987253/3025600) * u ^ 4 * v ^ 1 + (0) * u ^ 5 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 95943/756400 := by norm_num
  linarith

lemma Mpoly_le_2 (t : ℝ) (hl : 1/2 ≤ t) (hh : t ≤ 3/4) : Mpoly t ≤ 27 / 5 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 * (t - 1/2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 - u := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have ht : t = 1/2 + u / 4 := by rw [hu]; ring
  have key : 27 / 5 - Mpoly t = (931607/15128000) + ((987253/15128000) * u ^ 0 * v ^ 5 + (0) * u ^ 1 * v ^ 4 + (85063/302560) * u ^ 2 * v ^ 3 + (427345/242048) * u ^ 3 * v ^ 2 + (5694729/2420480) * u ^ 4 * v ^ 1 + (225263923/242048000) * u ^ 5 * v ^ 0) := by
    rw [hv, ht]; unfold Mpoly; ring
  have hpos : 0 ≤ (987253/15128000) * u ^ 0 * v ^ 5 + (0) * u ^ 1 * v ^ 4 + (85063/302560) * u ^ 2 * v ^ 3 + (427345/242048) * u ^ 3 * v ^ 2 + (5694729/2420480) * u ^ 4 * v ^ 1 + (225263923/242048000) * u ^ 5 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 931607/15128000 := by norm_num
  linarith

lemma Mpoly_le_3 (t : ℝ) (hl : 3/4 ≤ t) (hh : t ≤ 1) : Mpoly t ≤ 27 / 5 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 * (t - 3/4) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 - u := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hv0 : 0 ≤ v := by rw [hv, hu]; linarith
  have ht : t = 3/4 + u / 4 := by rw [hu]; ring
  have key : 27 / 5 - Mpoly t = (48033927/48409600) + ((0) * u ^ 0 * v ^ 5 + (111369343/48409600) * u ^ 1 * v ^ 4 + (262947949/24204800) * u ^ 2 * v ^ 3 + (459714461/24204800) * u ^ 3 * v ^ 2 + (141103993/9681920) * u ^ 4 * v ^ 1 + (200475513/48409600) * u ^ 5 * v ^ 0) := by
    rw [hv, ht]; unfold Mpoly; ring
  have hpos : 0 ≤ (0) * u ^ 0 * v ^ 5 + (111369343/48409600) * u ^ 1 * v ^ 4 + (262947949/24204800) * u ^ 2 * v ^ 3 + (459714461/24204800) * u ^ 3 * v ^ 2 + (141103993/9681920) * u ^ 4 * v ^ 1 + (200475513/48409600) * u ^ 5 * v ^ 0 := by positivity
  have hb : (0:ℝ) < 48033927/48409600 := by norm_num
  linarith

lemma Mpoly_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Mpoly t ≤ 27 / 5 := by
  rcases le_total t (1 / 4) with h | h
  · exact Mpoly_le_0 t h0 h
  rcases le_total t (1 / 2) with h' | h'
  · exact Mpoly_le_1 t h h'
  rcases le_total t (3 / 4) with h'' | h''
  · exact Mpoly_le_2 t h' h''
  · exact Mpoly_le_3 t h'' h1

lemma abs_mul_le_of {w W x X : ℝ} (hw : |w| ≤ W) (hx : |x| ≤ X) : |w * x| ≤ W * X := by
  rw [abs_mul]; exact mul_le_mul hw hx (abs_nonneg _) ((abs_nonneg _).trans hw)

set_option maxHeartbeats 1000000 in
lemma Hf2_bd {k b a t : ℝ} (hk : 61 ≤ k) (hb0 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (ha : 10 ≤ a)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : |a ^ 2 * Hf2 k b a t| ≤ 27 / 5 := by
  obtain ⟨hp0, hp1, hpa⟩ := ps_bd ha h0 h1
  obtain ⟨hq0, hqa⟩ := ps1_bd ha h0 h1
  have hr := ps2_bd ha h0 h1
  obtain ⟨he0, he1, hea⟩ := et_bd hk ha h0 h1
  obtain ⟨hf0, hfa⟩ := et1_bd hk ha h0 h1
  have hg := et2_bd hk ha h0 h1
  have ha2 : 100 ≤ a ^ 2 := by
    have := mul_le_mul ha ha (by norm_num) (by linarith)
    linarith
  have hX := Dg_bd hp0 hp1 he0 he1
  have hY := D1g_bd hp0 hp1 he0 he1 hq0 hf0
  have hZ := D2g_bd (p2 := ps2 a t) (e2 := et2 k a t) hp0 hp1 he0 he1 hq0 hf0
  -- scaled D-bounds
  have hXs : |a ^ 2 * Dg (ps a t) (et k a t)| ≤ (1 + t ^ 2) / 2 + 2 * t ^ 2 / 61 := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg (sq_nonneg a) hX.1, sq_nonneg t]
    · linarith [mul_le_mul_of_nonneg_left hX.2 (sq_nonneg a)]
  have hYs : |a ^ 2 * D1g (ps a t) (ps1 a t) (et k a t) (et1 k a t)| ≤ 65 * t / 61 := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg (sq_nonneg a) hY.1]
    · linarith [mul_le_mul_of_nonneg_left hY.2 (sq_nonneg a)]
  have hZs : |a ^ 2 * D2g (ps a t) (ps1 a t) (ps2 a t) (et k a t) (et1 k a t) (et2 k a t)| ≤ 1 + 4 / 61 + 1 / 50 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)] at hr hg
    have hf' : et1 k a t ≤ 2 / 6100 := by linarith [mul_nonneg (sub_nonneg.2 ha2) hf0]
    have hqf : (a ^ 2 * ps1 a t) * et1 k a t ≤ 1 * (2 / 6100) := mul_le_mul (by linarith) hf' hf0 (by norm_num)
    have hff : (a ^ 2 * et1 k a t) * et1 k a t ≤ (2 / 61) * (2 / 6100) := mul_le_mul (by linarith) hf' hf0 (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hZ (sq_nonneg a)
    linarith [hm, hqf, hff, hr, hg]
  have hW2 := Wf2_bd hb0 hb1 h0 h1
  have hW1 := Wf1_bd hb0 hb1 h0 h1
  obtain ⟨hW00, hW01⟩ := Wf_bd hb0 hb1 h0 h1
  have hW0 : |Wf b t| ≤ (1 - 30 * t / 31) * (1 - t ^ 2) ^ 2 := by rw [abs_of_nonneg hW00]; exact hW01
  have hW1' : |2 * Wf1 b t| ≤ 2 * ((1 - t ^ 2) ^ 2 + 4 * t * (1 - 30 * t / 31) * (1 - t ^ 2)) := by
    rw [abs_mul, abs_two]; linarith
  have e : a ^ 2 * Hf2 k b a t = Wf2 b t * (a ^ 2 * Dg (ps a t) (et k a t))
      + 2 * Wf1 b t * (a ^ 2 * D1g (ps a t) (ps1 a t) (et k a t) (et1 k a t))
      + Wf b t * (a ^ 2 * D2g (ps a t) (ps1 a t) (ps2 a t) (et k a t) (et1 k a t) (et2 k a t)) := by
    unfold Hf2; ring
  rw [e]
  have hP := Mpoly_le h0 h1
  unfold Mpoly at hP
  have t1 := abs_mul_le_of hW2 hXs
  have t2 := abs_mul_le_of hW1' hYs
  have t3 := abs_mul_le_of hW0 hZs
  have tri := abs_add_three (Wf2 b t * (a ^ 2 * Dg (ps a t) (et k a t)))
    (2 * Wf1 b t * (a ^ 2 * D1g (ps a t) (ps1 a t) (et k a t) (et1 k a t)))
    (Wf b t * (a ^ 2 * D2g (ps a t) (ps1 a t) (ps2 a t) (et k a t) (et1 k a t) (et2 k a t)))
  linarith [t1, t2, t3, tri, hP]

/-! ### the factorisation `F = K (W − H)` -/

lemma Fprof_eq {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Fprof m a t = ((2 * (m:ℝ) + 1) / (2 * (m:ℝ))) ^ 2 / (4 * a ^ 2) *
      (Wf ((m:ℝ) / ((m:ℝ) + 1)) t - Hf (2 * (m:ℝ) + 1) ((m:ℝ) / ((m:ℝ) + 1)) a t) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hR0 := Rf_pos ha t
  have hc0 := cA_pos a
  have hS : cA a + Rf a t ≠ 0 := by positivity
  have hcR : cA a - Rf a t = (1 - t ^ 2) / (cA a + Rf a t) := by
    rw [eq_div_iff hS]; linear_combination cA_sq a - Rf_sq a t
  have hg : gprof m a t = (1 - t ^ 2) / (cA a + Rf a t) * (1 + a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + t ^ 2))) := by
    rw [← hcR]; rfl
  have hX : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hm1 : (m:ℝ) + 1 ≠ 0 := by positivity
  have hk : 2 * (m:ℝ) + 1 ≠ 0 := by positivity
  have hm0 : (m:ℝ) ≠ 0 := hmR.ne'
  have ha0 : a ≠ 0 := ha.ne'
  unfold Fprof
  rw [hg]
  unfold Hf Wf Dg ps et
  field_simp <;> ring

/-! ### LemmaC_large -/

theorem lemmaC_large_proof : LemmaC_large := by
  intro m hm a ha ξ hξ
  have hm0 : 0 < m := by omega
  have hmR : (30:ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : 0 < a := by linarith
  have hξ0 : 0 < ξ := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (m:ℝ) / ((m:ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * (m:ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((2 * (m:ℝ) + 1) / (2 * (m:ℝ))) ^ 2 / (4 * a ^ 2) := ⟨_, rfl⟩
  have hk61 : 61 ≤ k := by rw [hk]; linarith
  have hk0 : 0 < k := by linarith
  have hb1 : b ≤ 1 := by rw [hb, div_le_one₀ (by positivity)]; linarith
  have hb0 : 30 / 31 ≤ b := by rw [hb, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hFe : ∀ t, Fprof m a t = K * (Wf b t - Hf k b a t) := by
    intro t; rw [hK, hb, hk]; exact Fprof_eq hm0 ha0 t
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hWc : Continuous (Wf b) := by unfold Wf; fun_prop
  have hHc : Continuous (Hf k b a) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_Hf hk0 ha0 b t).continuousAt
  have hiW : IntervalIntegrable (fun t => Wf b t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hWc.mul hcc).intervalIntegrable 0 1
  have hiH : IntervalIntegrable (fun t => Hf k b a t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hHc.mul hcc).intervalIntegrable 0 1
  have hsplit : ∫ t in (0:ℝ)..1, Fprof m a t * Real.cos (ξ * t) =
      K * ((∫ t in (0:ℝ)..1, Wf b t * Real.cos (ξ * t)) - ∫ t in (0:ℝ)..1, Hf k b a t * Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_sub hiW hiH, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hFe t]
    ring
  have hW := W_cos hξ0.ne' b
  have hy0 : 0 ≤ ξ⁻¹ := inv_nonneg.2 hξ0.le
  have hy1 : ξ⁻¹ ≤ 50 / 157 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hξ0 (by norm_num)]; linarith
  have hmain := WDG234LA.main_delta ξ⁻¹ (Real.cos ξ) (Real.sin ξ) (1 - b) hy0 hy1
    (Real.cos_sq_add_sin_sq ξ) (by linarith) (by linarith)
  have hH := ibp_cos2 (Hf k b a) (Hf1 k b a) (Hf2 k b a) hξ0.ne' (hasDerivAt_Hf hk0 ha0 b)
    (hasDerivAt_Hf1 hk0 ha0 b) (cont_Hf2 hk0 ha0 b) (Hf_one k b a) (Hf1_one k b a)
  have ha2 : 100 ≤ a ^ 2 := by nlinarith
  have hB0 : |Hf1 k b a 0| ≤ 1 / (2 * a ^ 2) := by
    rw [Hf1_zero]
    obtain ⟨hp0, hp1, hpa⟩ := ps_bd (t := 0) ha le_rfl zero_le_one
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ b), abs_of_nonneg hp0, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hp0) (sq_nonneg a)]
  have hB2 : |∫ t in (0:ℝ)..1, Hf2 k b a t * Real.cos (ξ * t)| ≤ 27 / 5 / a ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := 27 / 5 / a ^ 2)
      (f := fun t => Hf2 k b a t * Real.cos (ξ * t)) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        show ‖Hf2 k b a t * Real.cos (ξ * t)‖ ≤ 27 / 5 / a ^ 2
        have h2 := Hf2_bd hk61 hb0 hb1 ha ht.1.le ht.2
        have hc := Real.abs_cos_le_one (ξ * t)
        rw [Real.norm_eq_abs, abs_mul]
        rw [abs_mul, abs_of_nonneg (sq_nonneg a)] at h2
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (abs_nonneg (Hf2 k b a t))) (sq_nonneg a),
          abs_nonneg (Hf2 k b a t)])
    rw [Real.norm_eq_abs] at h
    have h01 : |(1:ℝ) - 0| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact h
  have hfin : 0 < ξ ^ 2 * ∫ t in (0:ℝ)..1, Fprof m a t * Real.cos (ξ * t) := by
    rw [hsplit]
    have e : ξ ^ 2 * (K * ((∫ t in (0:ℝ)..1, Wf b t * Real.cos (ξ * t)) - ∫ t in (0:ℝ)..1, Hf k b a t * Real.cos (ξ * t)))
        = K * (ξ ^ 2 * (∫ t in (0:ℝ)..1, Wf b t * Real.cos (ξ * t)) - ξ ^ 2 * ∫ t in (0:ℝ)..1, Hf k b a t * Real.cos (ξ * t)) := by
      ring
    rw [e, hW, hH]
    apply mul_pos hK0
    have h1 : 1 / (2 * a ^ 2) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 27 / 5 / a ^ 2 ≤ 27 / 500 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    obtain ⟨hb0a, hb0b⟩ := abs_le.mp hB0
    obtain ⟨hb2a, hb2b⟩ := abs_le.mp hB2
    unfold mainE
    linarith [hmain]
  unfold LemmaCcos
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_nonneg (sq_nonneg ξ) (neg_nonneg.2 hneg.le)]

/-- Lemma C from the two computer-assisted pieces (END 1 and large `a` proved here). -/
theorem lemmaC_of_small_window (h2 : LemmaC_small) (h3 : LemmaC_window) : LemmaC :=
  lemmaC_of_split lemmaC_end1_proof h2 h3 lemmaC_large_proof

end WDG234LC

namespace WDJ234

/-! ## Fixed-point interval arithmetic (scale `D = 2^64`), kernel-evaluable -/

/-- fixed-point scale `D = 2^64` -/
def D : ℤ := 18446744073709551616

/-- floor / ceiling division by `D` -/
def fd (p : ℤ) : ℤ := p / D
def cd (p : ℤ) : ℤ := -((-p) / D)

/-- an interval `[lo/D, hi/D]` -/
structure Iz where
  lo : ℤ
  hi : ℤ

def Iz.pt (v : ℤ) : Iz := ⟨v, v⟩
def Iz.add (I J : Iz) : Iz := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iz.neg (I : Iz) : Iz := ⟨-I.hi, -I.lo⟩
def Iz.sub (I J : Iz) : Iz := ⟨I.lo - J.hi, I.hi - J.lo⟩
def Iz.mul (I J : Iz) : Iz :=
  ⟨fd (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))),
   cd (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))⟩
/-- inverse of a positive interval -/
def Iz.inv (I : Iz) : Option Iz :=
  if 0 < I.lo then some ⟨(D * D) / I.hi, -((-(D * D)) / I.lo)⟩ else none
/-- square root of a nonnegative interval -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then isqrtAux n f ((x + n / x) / 2) else x
/-- Newton integer square root (any result is fine: `sqLo`/`sqHi` check it) -/
def isqrt (n : ℕ) : ℕ := isqrtAux n 80 (1 <<< (n.log2 / 2 + 1))
def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0
def sqHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1
def Iz.sqrt (I : Iz) : Option Iz :=
  if 0 ≤ I.lo then some ⟨(sqLo (I.lo.toNat * D.toNat) : ℤ), (sqHi (I.hi.toNat * D.toNat) : ℤ)⟩ else none
/-- the integer constant `k` -/
def Iz.c (k : ℤ) : Iz := ⟨k * D, k * D⟩
def Iz.half : Iz := ⟨D / 2, D / 2⟩
/-- upper bound of `|x|` -/
def Iz.absUp (I : Iz) : ℤ := max I.hi (-I.lo)

/-- interval enclosure of `F''` (straight-line program; mirrors `F2s`) -/
def F2iv (T A E B : Iz) : Option Iz := do
  let one := Iz.c 1
  let a2 := A.mul A
  let t2 := T.mul T
  let R ← (a2.add t2).sqrt
  let c ← (one.add a2).sqrt
  let icR ← (c.add R).inv
  let n := (one.sub t2).mul icR
  let iR ← R.inv
  let iR2 := iR.mul iR
  let iR4 := iR2.mul iR2
  let n1 := (T.mul iR).neg
  let n2 := ((a2.mul iR2).mul iR).neg
  let ea := E.mul a2
  let q := one.add ((ea.mul iR2).mul Iz.half)
  let q1 := ((ea.mul T).mul iR4).neg
  let q2 := ((ea.mul iR4).neg).add ((((Iz.c 4).mul ea).mul t2).mul (iR4.mul iR2))
  let g := n.mul q
  let g1 := (n1.mul q).add (n.mul q1)
  let g2 := ((n2.mul q).add ((Iz.c 2).mul (n1.mul q1))).add (n.mul q2)
  let bt := one.sub (B.mul T)
  pure ((bt.mul (((Iz.c 2).mul (g1.mul g1)).add ((Iz.c 2).mul (g.mul g2)))).sub
    ((Iz.c 4).mul (B.mul (g.mul g1))))

/-- the `t`-piece `[i/N, (i+1)/N]` (`N` divides `D`) -/
def tpiece (N i : ℕ) : Iz := ⟨(i : ℤ) * (D / N), ((i : ℤ) + 1) * (D / N)⟩

/-- `lo_i ≤ (F''-enclosure on piece i).lo` for every piece -/
def losOK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match F2iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOK N A E B (i + 1) ls

/-- rotation `(C + iS)(c + is)` -/
def rot (C S c s : Iz) : Iz × Iz := ((C.mul c).sub (S.mul s), (S.mul c).add (C.mul s))

/-- `[(C_1,S_1), …, (C_k,S_k)]`, `(C_{j+1}, S_{j+1}) = rot (C_j, S_j) (c, s)` -/
def rowAux (c s : Iz) : ℕ → Iz → Iz → List (Iz × Iz)
  | 0, _, _ => []
  | k + 1, C, S => match rot C S c s with
    | (C', S') => (C', S') :: rowAux c s k C' S'

/-- `[l_0 − l_1, …, l_{n−2} − l_{n−1}, l_{n−1}]` -/
def diffs : List ℤ → List ℤ
  | [] => []
  | [l] => [l]
  | l :: l' :: ls => (l - l') :: diffs (l' :: ls)

/-- exact integer × interval (scale `D · D`) -/
def smul (k : ℤ) (I : Iz) : Iz := if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- `(Σ d_j S_j, Σ j d_j C_j)` over `j = i, i+1, …` (exact, scale `D²`) -/
def accT : ℕ → List ℤ → List (Iz × Iz) → Iz × Iz
  | _, [], _ => (Iz.pt 0, Iz.pt 0)
  | _, _ :: _, [] => (Iz.pt 0, Iz.pt 0)
  | j, d :: ds, cs :: rs => match accT (j + 1) ds rs with
    | (T1, T2) => ((smul d cs.2).add T1, (smul ((j : ℤ) * d) cs.1).add T2)

/-- sum and `Σ |l_i| ((i+1)³ − i³)` -/
def sumL : List ℤ → ℤ
  | [] => 0
  | l :: ls => l + sumL ls
def absL : List ℤ → ℤ
  | [] => 0
  | l :: ls => |l| + absL ls
def s3L : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, l :: ls => |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + s3L (i + 1) ls

/-- the check at the centre `x = k/4` (ξ-cell `[x − 1/4, x + 1/4]`) for one `a`-cell with lower bounds `los`, given the trig row:
`J(x) − |J'(x)|/4 − L/32 > 0` multiplied by `96 N³ k² D²` -/
def centreOK (N : ℕ) (los : List ℤ) (k : ℤ) (row : List (Iz × Iz)) : Bool :=
  match accT 1 (diffs los) row with
  | (T1, T2) => decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

/-- a cell: `a`-box, lower bounds, number of centres -/
structure Cell where
  A : Iz
  los : List ℤ
  G : ℕ

/-- the fixed `ε`- and `β`-boxes: `[0, 1/30]`, `[30/31, 1]` (outward) -/
def Ebox : Iz := ⟨0, 614891469123651721⟩
def Bbox : Iz := ⟨17851687813267308015, 18446744073709551616⟩

/-- per-cell checks: lower bounds, positivity of `A`, tail `A·(3 + G/2) ≥ V` -/
def cellPre (N : ℕ) (cl : Cell) : Bool :=
  losOK N cl.A Ebox Bbox 0 cl.los && decide (0 < sumL cl.los) &&
  decide (2 * (N : ℤ) * absL (diffs cl.los) ≤ sumL cl.los * (6 + (cl.G : ℤ)))

/-- centres `g, g+1, …` (`k` of them); `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)`, `(zc, zs) ∋ (cos, sin)(2θ₀)`, `θ₀ = 1/(4N)` -/
def centres (N : ℕ) (cells : List Cell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    (cells.all fun cl => decide (cl.G ≤ g) || centreOK N cl.los (13 + 2 * (g : ℤ)) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => centres N cells zc zs k (g + 1) c' s')

/-- `(cos, sin)(k θ)` from `(cos, sin) θ` -/
def zpow (c s : Iz) : ℕ → Iz × Iz
  | 0 => (Iz.c 1, Iz.pt 0)
  | k + 1 => match zpow c s k with
    | (C, S) => rot C S c s

/-- the whole check of a group of `a`-cells; `(z0c, z0s) ∋ (cos, sin)(1/(4N))`, `GM` = max centres -/
def groupOK (N GM : ℕ) (z0c z0s : Iz) (cells : List Cell) : Bool :=
  (cells.all fun cl => cellPre N cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => centres N cells zc zs GM 0 c s)

/-! ## Soundness of the fixed-point interval arithmetic -/

/-- real value of a fixed-point integer -/
noncomputable def vz (v : ℤ) : ℝ := (v : ℝ) / (D : ℝ)

def Iz.mem (x : ℝ) (I : Iz) : Prop := vz I.lo ≤ x ∧ x ≤ vz I.hi

lemma D_posZ : (0 : ℤ) < D := by norm_num [D]
lemma D_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_posZ

lemma vz_add (u v : ℤ) : vz (u + v) = vz u + vz v := by unfold vz; push_cast; ring
lemma vz_neg (u : ℤ) : vz (-u) = -vz u := by unfold vz; push_cast; ring
lemma vz_sub (u v : ℤ) : vz (u - v) = vz u - vz v := by unfold vz; push_cast; ring
lemma vz_mul (u v : ℤ) : vz u * vz v = ((u * v : ℤ) : ℝ) / (D : ℝ) ^ 2 := by unfold vz; push_cast; ring
lemma vz_le {u v : ℤ} (h : u ≤ v) : vz u ≤ vz v := by
  unfold vz; exact div_le_div_of_nonneg_right (by exact_mod_cast h) D_pos.le
lemma vz_D : vz D = 1 := by unfold vz; exact div_self (ne_of_gt D_pos)
lemma vz_cD (k : ℤ) : vz (k * D) = k := by unfold vz; push_cast; field_simp [ne_of_gt D_pos]

lemma fd_le (p : ℤ) : vz (fd p) ≤ (p : ℝ) / (D : ℝ) ^ 2 := by
  unfold vz fd
  have h := Int.ediv_mul_le p (ne_of_gt D_posZ)
  have h' : ((p / D : ℤ) : ℝ) * (D : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ D_pos (pow_pos D_pos 2)]
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma le_cd (p : ℤ) : (p : ℝ) / (D : ℝ) ^ 2 ≤ vz (cd p) := by
  unfold vz cd
  have h := Int.ediv_mul_le (-p) (ne_of_gt D_posZ)
  have h' : (((-p) / D : ℤ) : ℝ) * (D : ℝ) ≤ -(p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (pow_pos D_pos 2) D_pos]
  push_cast
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma mem_pt (v : ℤ) : (Iz.pt v).mem (vz v) := ⟨le_rfl, le_rfl⟩
lemma mem_c (k : ℤ) : (Iz.c k).mem (k : ℝ) := by
  unfold Iz.mem Iz.c; simp only [vz_cD]; exact ⟨le_rfl, le_rfl⟩
lemma mem_half : Iz.half.mem (1 / 2) := by
  unfold Iz.mem Iz.half vz; norm_num [D]

lemma mem_add {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  unfold Iz.mem Iz.add at *; simp only [vz_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
lemma mem_neg {x : ℝ} {I : Iz} (hx : I.mem x) : I.neg.mem (-x) := by
  unfold Iz.mem Iz.neg at *; simp only [vz_neg]; constructor <;> linarith [hx.1, hx.2]
lemma mem_sub {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  unfold Iz.mem Iz.sub at *; simp only [vz_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mul_lo_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 ha
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2.trans h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 hb
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2.trans h1)

lemma le_mul_hi {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 hb
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 ha
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma divD2_le {p q : ℤ} (h : p ≤ q) : (p : ℝ) / (D : ℝ) ^ 2 ≤ (q : ℝ) / (D : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma mem_mul {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have lo := mul_lo_le h1 h2 h3 h4
  have hi := le_mul_hi h1 h2 h3 h4
  rw [vz_mul, vz_mul, vz_mul, vz_mul] at lo hi
  unfold Iz.mem Iz.mul
  constructor
  · refine le_trans (fd_le _) (le_trans ?_ lo)
    refine le_min (le_min (divD2_le ?_) (divD2_le ?_)) (le_min (divD2_le ?_) (divD2_le ?_))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine le_trans hi (le_trans ?_ (le_cd _))
    refine max_le (max_le (divD2_le ?_) (divD2_le ?_)) (max_le (divD2_le ?_) (divD2_le ?_))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- `vz (p / q) ≤ vz p / vz q`-type bounds: `⌊P/q⌋/D ≤ P/(q D)` and `P/(qD) ≤ ⌈P/q⌉/D` for `q > 0` -/
lemma ediv_le (P q : ℤ) (hq : 0 < q) : vz (P / q) ≤ (P : ℝ) / ((q : ℝ) * D) := by
  unfold vz
  have h := Int.ediv_mul_le P (ne_of_gt hq)
  have h' : ((P / q : ℤ) : ℝ) * (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ D_pos (mul_pos hq' D_pos)]
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma le_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (-((-P) / q)) := by
  unfold vz
  have h := Int.ediv_mul_le (-P) (ne_of_gt hq)
  have h' : (((-P) / q : ℤ) : ℝ) * (q : ℝ) ≤ -(P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (mul_pos hq' D_pos) D_pos]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma mem_inv {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.inv = some J) : J.mem x⁻¹ := by
  unfold Iz.inv at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hlo : (0 : ℝ) < vz I.lo := by unfold vz; exact div_pos (by exact_mod_cast hc) D_pos
  have hhiZ : 0 < I.hi := by
    by_contra hh; push_neg at hh
    have : vz I.hi ≤ 0 := by unfold vz; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) D_pos.le
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le hlo h1
  unfold Iz.mem
  constructor
  · refine le_trans (ediv_le _ _ hhiZ) ?_
    have e : (((D * D : ℤ) : ℝ)) / (((I.hi : ℤ) : ℝ) * D) = (vz I.hi)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hx0 h2
  · refine le_trans ?_ (le_cdiv _ _ hc)
    have e : (((D * D : ℤ) : ℝ)) / (((I.lo : ℤ) : ℝ) * D) = (vz I.lo)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hlo h1

lemma isqrt_any_lo (n : ℕ) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp
lemma isqrt_any_hi (n : ℕ) : n ≤ sqHi n * sqHi n := by
  unfold sqHi; split_ifs with h1 h2
  · exact h1
  · exact h2
  · nlinarith

lemma mem_sqrt {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.sqrt = some J) : J.mem (Real.sqrt x) := by
  unfold Iz.sqrt at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hDp := D_pos
  have hD : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast Int.toNat_of_nonneg D_posZ.le
  have hlo : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
  have hlo0 : (0 : ℝ) ≤ I.lo := by exact_mod_cast hc
  have hx0 : 0 ≤ x := le_trans (div_nonneg hlo0 hDp.le) h1
  have hhi0 : 0 ≤ I.hi := by
    by_contra hh
    push_neg at hh
    have : vz I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) hDp
    linarith
  have hhi : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi0
  have h1' : (I.lo : ℝ) ≤ x * D := by
    have := (div_le_iff₀ hDp).1 h1; linarith
  have h2' : x * D ≤ (I.hi : ℝ) := by
    have := (le_div_iff₀ hDp).1 h2; linarith
  unfold Iz.mem vz
  push_cast
  constructor
  · set r := sqLo (I.lo.toNat * D.toNat)
    have hs : ((r * r : ℕ) : ℝ) ≤ ((I.lo.toNat * D.toNat : ℕ) : ℝ) := by exact_mod_cast isqrt_any_lo _
    push_cast at hs
    rw [hlo, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.le_sqrt hr0 hx0, div_pow, div_le_iff₀ (pow_pos hDp 2)]
    nlinarith
  · set r := sqHi (I.hi.toNat * D.toNat)
    have hs : ((I.hi.toNat * D.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast isqrt_any_hi _
    push_cast at hs
    rw [hhi, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.sqrt_le_left hr0, div_pow, le_div_iff₀ (pow_pos hDp 2)]
    nlinarith

/-! ## The profile, its closed-form derivatives, and the IBP identity -/

noncomputable def Rr (a t : ℝ) : ℝ := Real.sqrt (a * a + t * t)
noncomputable def cc (a : ℝ) : ℝ := Real.sqrt (1 + a * a)
noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])
lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))
lemma iR_mul {a : ℝ} (ha : 0 < a) (t : ℝ) : Rr a t * iR a t = 1 := mul_inv_cancel₀ (Rr_pos ha t).ne'

noncomputable def nnf (a t : ℝ) : ℝ := cc a - Rr a t
noncomputable def n1f (a t : ℝ) : ℝ := -(t * iR a t)
noncomputable def n2f (a t : ℝ) : ℝ := -((a * a * (iR a t * iR a t)) * iR a t)
noncomputable def qf (a e t : ℝ) : ℝ := 1 + (e * (a * a) * (iR a t * iR a t)) * (1 / 2)
noncomputable def q1f (a e t : ℝ) : ℝ := -((e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)))
noncomputable def q2f (a e t : ℝ) : ℝ := -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
    (4 * (e * (a * a)) * (t * t)) * (((iR a t * iR a t) * (iR a t * iR a t)) * (iR a t * iR a t))
noncomputable def ggf (a e t : ℝ) : ℝ := nnf a t * qf a e t
noncomputable def g1f (a e t : ℝ) : ℝ := n1f a t * qf a e t + nnf a t * q1f a e t
noncomputable def g2f (a e t : ℝ) : ℝ := (n2f a t * qf a e t + 2 * (n1f a t * q1f a e t)) + nnf a t * q2f a e t
noncomputable def FFf (a e b t : ℝ) : ℝ := (1 - b * t) * (ggf a e t * ggf a e t)
noncomputable def F1f (a e b t : ℝ) : ℝ := -b * (ggf a e t * ggf a e t) + (1 - b * t) * (2 * (ggf a e t * g1f a e t))
noncomputable def F2f (a e b t : ℝ) : ℝ :=
  (1 - b * t) * (2 * (g1f a e t * g1f a e t) + 2 * (ggf a e t * g2f a e t)) - 4 * (b * (ggf a e t * g1f a e t))

section deriv
variable {a : ℝ} (ha : 0 < a) (e b : ℝ)
include ha

lemma hd_Rr (t : ℝ) : HasDerivAt (fun t => Rr a t) (t * iR a t) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * a + t * t) (1 * t + t * 1) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_add (a * a)
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have h2 := h1.sqrt hu.ne'
  have hs : Real.sqrt (a * a + t * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  refine h2.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR Rr
  field_simp
  ring

lemma hd_iR (t : ℝ) : HasDerivAt (fun t => iR a t) (-(t * iR a t) * (iR a t * iR a t)) t := by
  have := (hd_Rr ha t).inv (Rr_pos ha t).ne'
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR
  ring

lemma hd_nn (t : ℝ) : HasDerivAt (fun t => nnf a t) (n1f a t) t := by
  have := (hd_Rr ha t).const_sub (cc a)
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n1f
  ring

lemma hd_n1 (t : ℝ) : HasDerivAt (fun t => n1f a t) (n2f a t) t := by
  have h := ((hasDerivAt_id' t).mul (hd_iR ha t)).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n2f
  have hm := iR_mul ha t
  have hs := Rr_sq a t
  linear_combination (iR a t * (1 + Rr a t * iR a t)) * hm - (iR a t) ^ 3 * hs

lemma hd_q (t : ℝ) : HasDerivAt (fun t => qf a e t) (q1f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hu.mul hu).const_mul (e * (a * a))).mul_const (1 / 2)).const_add 1
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q1f
  ring

lemma hd_q1 (t : ℝ) : HasDerivAt (fun t => q1f a e t) (q2f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hasDerivAt_id' t).const_mul (e * (a * a))).mul ((hu.mul hu).mul (hu.mul hu))).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q2f
  ring

lemma hd_g (t : ℝ) : HasDerivAt (fun t => ggf a e t) (g1f a e t) t :=
  (hd_nn ha t).mul (hd_q ha e t)

lemma hd_g1 (t : ℝ) : HasDerivAt (fun t => g1f a e t) (g2f a e t) t := by
  have h := ((hd_n1 ha t).mul (hd_q ha e t)).add ((hd_nn ha t).mul (hd_q1 ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold g2f
  ring

lemma hd_F (t : ℝ) : HasDerivAt (fun t => FFf a e b t) (F1f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have h := hb.mul ((hd_g ha e t).mul (hd_g ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F1f
  ring

lemma hd_F1 (t : ℝ) : HasDerivAt (fun t => F1f a e b t) (F2f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have hgg := (hd_g ha e t).mul (hd_g ha e t)
  have hgg1 := (hd_g ha e t).mul (hd_g1 ha e t)
  have h := (hgg.const_mul (-b)).add (hb.mul (hgg1.const_mul 2))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F2f
  ring

lemma cont_iR : Continuous (fun t => iR a t) := by
  have hR : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop
  exact hR.inv₀ (fun t => (Rr_pos ha t).ne')

lemma cont_Rr : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop

lemma cont_F2 : Continuous (fun t => F2f a e b t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold F2f g1f g2f ggf nnf n1f n2f qf q1f q2f
  fun_prop

end deriv

lemma Rr_one (a : ℝ) : Rr a 1 = cc a := by
  unfold Rr cc; congr 1; ring

lemma FF_one (a e b : ℝ) : FFf a e b 1 = 0 := by
  simp [FFf, ggf, nnf, Rr_one]
lemma F1_one (a e b : ℝ) : F1f a e b 1 = 0 := by
  simp [F1f, ggf, nnf, Rr_one]

/-- two integrations by parts as one FTC (wDG `ibp_cos2`, r10/lean/LargeFull.lean) -/
lemma ibp_cos2 (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hc2 : Continuous f2) (h1 : f 1 = 0) (h1' : f1 1 = 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t) = -(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t => f t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hcf.mul hcc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f2 t * Real.cos (ξ * t) / ξ ^ 2) MeasureTheory.volume 0 1 :=
    ((hc2.mul hcc).div_const _).intervalIntegrable 0 1
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => f t * Real.sin (ξ * t) / ξ + f1 t * Real.cos (ξ * t) / ξ ^ 2)
      (f t * Real.cos (ξ * t) + f2 t * Real.cos (ξ * t) / ξ ^ 2) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).fun_mul hs).div_const ξ).fun_add (((hf1 t).fun_mul hc).div_const (ξ ^ 2))
    refine h.congr_deriv ?_
    field_simp <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hFTC
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

/-- `ξ² ∫₀¹ F cos ξt = ∫₀¹ F'' (1 − cos ξt)` for the profile -/
lemma ibp_main {a : ℝ} (ha : 0 < a) (e b : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * Real.cos (ξ * t)
      = ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t)) := by
  rw [ibp_cos2 (fun t => FFf a e b t) (fun t => F1f a e b t) (fun t => F2f a e b t) hξ
    (hd_F ha e b) (hd_F1 ha e b) (cont_F2 ha e b) (FF_one a e b) (F1_one a e b)]
  have hc2 := cont_F2 ha e b
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hftc : ∫ t in (0:ℝ)..1, F2f a e b t = F1f a e b 1 - F1f a e b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_F1 ha e b t) (hc2.intervalIntegrable 0 1)
  have hi1 : IntervalIntegrable (fun t => F2f a e b t) MeasureTheory.volume 0 1 := hc2.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => F2f a e b t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hc2.mul hcc).intervalIntegrable 0 1
  have e2 : ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t))
      = (∫ t in (0:ℝ)..1, F2f a e b t) - ∫ t in (0:ℝ)..1, F2f a e b t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; funext t; ring
  rw [e2, hftc, F1_one]
  ring

/-! ## Second-order Taylor bound and the pointwise cosine step (copied verbatim from wDG r10/lean/Chord.lean, WDG234L5, compiled there) -/

lemma hd_tsq' (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/-- one side, `d ≥ 0`: `f'' ≥ −M` ⇒ `f d − f 0 − d f'(0) ≥ −M d²/2` -/
lemma taylor2_lower {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, -M ≤ f'' x) {d : ℝ} (hd : 0 ≤ d) :
    -(M * d ^ 2 / 2) ≤ f d - f 0 - d * f' 0 := by
  have hp1 : ∀ y, HasDerivAt (fun y => f' y - f' 0 + M * y) (f'' y + M) y := by
    intro y
    refine (((hf' y).sub_const (f' 0)).fun_add ((hasDerivAt_id y).const_mul M)).congr_deriv ?_
    simp
  have hp0 : ∀ y, HasDerivAt (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (f' y - f' 0 + M * y) y := by
    intro y
    refine ((((hf y).sub_const (f 0)).fun_sub ((hasDerivAt_id y).mul_const (f' 0))).fun_add
      ((hd_tsq' y).const_mul (M / 2))).congr_deriv ?_
    ring
  have h1 : MonotoneOn (fun y => f' y - f' 0 + M * y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f'' y + M)
    · exact (continuous_iff_continuousAt.2 fun y => (hp1 y).continuousAt).continuousOn
    · intro y _; exact (hp1 y).hasDerivWithinAt
    · intro y _; have := hM y; show 0 ≤ f'' y + M; linarith
  have h2 : MonotoneOn (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f' y - f' 0 + M * y)
    · exact (continuous_iff_continuousAt.2 fun y => (hp0 y).continuousAt).continuousOn
    · intro y _; exact (hp0 y).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (0:ℝ) < y := hy
      have h := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy'.le) hy'.le
      simp only [sub_self, mul_zero, add_zero] at h
      exact h
  have h := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd) hd
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  linarith

/-- SECOND-ORDER TAYLOR BOUND: `|f''| ≤ M` everywhere ⇒ `|f d − f 0 − d f'(0)| ≤ M d²/2` (every real `d`) -/
lemma taylor2_abs {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, |f'' x| ≤ M) (d : ℝ) :
    |f d - f 0 - d * f' 0| ≤ M * d ^ 2 / 2 := by
  have hlo : ∀ x, -M ≤ f'' x := fun x => by linarith [neg_abs_le (f'' x), hM x]
  have hup : ∀ x, -M ≤ -f'' x := fun x => by linarith [le_abs_self (f'' x), hM x]
  have hnf : ∀ x, HasDerivAt (fun x => -f x) (-f' x) x := fun x => (hf x).neg
  have hnf' : ∀ x, HasDerivAt (fun x => -f' x) (-f'' x) x := fun x => (hf' x).neg
  -- reflected function g(y) = f(−y)
  have hg : ∀ x, HasDerivAt (fun y => f (-y)) (-f' (-x)) x := by
    intro x
    have := (hf (-x)).comp x (hasDerivAt_neg x)
    refine this.congr_deriv ?_
    ring
  have hg' : ∀ x, HasDerivAt (fun y => -f' (-y)) (f'' (-x)) x := by
    intro x
    have := ((hf' (-x)).comp x (hasDerivAt_neg x)).neg
    refine this.congr_deriv ?_
    ring
  rw [abs_le]
  rcases le_total 0 d with hd | hd
  · have a1 := taylor2_lower hf hf' hlo hd
    have a2 := taylor2_lower hnf hnf' hup hd
    constructor <;> linarith
  · have hd' : 0 ≤ -d := by linarith
    have a1 := taylor2_lower hg hg' (fun x => hlo (-x)) hd'
    have hgn : ∀ x, HasDerivAt (fun y => -f (-y)) (f' (-x)) x := by
      intro x; refine ((hg x).neg).congr_deriv ?_; ring
    have hgn' : ∀ x, HasDerivAt (fun y => f' (-y)) (-f'' (-x)) x := by
      intro x; refine ((hf' (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_; ring
    have a2 := taylor2_lower hgn hgn' (fun x => hup (-x)) hd'
    simp only [neg_neg, neg_zero] at a1 a2
    constructor <;> nlinarith [a1, a2]

/-- (L7) pointwise cosine step: `|cos((x+d)t) − cos(xt) + d t sin(xt)| ≤ d² t²/2` -/
lemma cos_step (x d t : ℝ) :
    |Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)| ≤ t ^ 2 * d ^ 2 / 2 := by
  have hf : ∀ y, HasDerivAt (fun y => Real.cos ((x + y) * t)) (-(t * Real.sin ((x + y) * t))) y := by
    intro y
    have := (((hasDerivAt_id y).const_add x).mul_const t).cos
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hf' : ∀ y, HasDerivAt (fun y => -(t * Real.sin ((x + y) * t))) (-(t ^ 2 * Real.cos ((x + y) * t))) y := by
    intro y
    have := ((((hasDerivAt_id y).const_add x).mul_const t).sin.const_mul t).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hM : ∀ y, |-(t ^ 2 * Real.cos ((x + y) * t))| ≤ t ^ 2 := by
    intro y
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_cos_le_one _)
  have h := taylor2_abs hf hf' hM d
  simp only [add_zero] at h
  have e : Real.cos ((x + d) * t) - Real.cos (x * t) - d * -(t * Real.sin (x * t))
      = Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t) := by ring
  rw [e] at h
  exact h

/-! ## Soundness of the `F''` enclosure and of the piecewise lower bounds -/

lemma nn_eq {a : ℝ} (ha : 0 < a) (t : ℝ) : (1 - t * t) * (cc a + Rr a t)⁻¹ = nnf a t := by
  have hc : 0 < cc a := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg a])
  have hR := Rr_pos ha t
  have hcs : cc a * cc a = 1 + a * a := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg a])
  have hRs := Rr_sq a t
  have hne : cc a + Rr a t ≠ 0 := (add_pos hc hR).ne'
  unfold nnf
  rw [← div_eq_mul_inv, div_eq_iff hne]
  linear_combination (-1 : ℝ) * hcs + hRs

lemma mem_one : (Iz.c 1).mem 1 := by simpa using mem_c 1
lemma mem_two : (Iz.c 2).mem 2 := by simpa using mem_c 2
lemma mem_four : (Iz.c 4).mem 4 := by simpa using mem_c 4

theorem F2iv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : F2iv T A E B = some J) :
    J.mem (F2f a e b t) := by
  unfold F2iv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨R, hR, c, hc, icR, hicR, iRv, hiR, rfl⟩ := h
  have ma2 := mem_mul ha ha
  have mt2 := mem_mul ht ht
  have mR : R.mem (Rr a t) := mem_sqrt (mem_add ma2 mt2) hR
  have mc : c.mem (cc a) := mem_sqrt (mem_add mem_one ma2) hc
  have micR : icR.mem (cc a + Rr a t)⁻¹ := mem_inv (mem_add mc mR) hicR
  have mn : (((Iz.c 1).sub (T.mul T)).mul icR).mem (nnf a t) := by
    rw [← nn_eq ha0 t]; exact mem_mul (mem_sub mem_one mt2) micR
  have miR : iRv.mem (iR a t) := mem_inv mR hiR
  have miR2 := mem_mul miR miR
  have miR4 := mem_mul miR2 miR2
  have mn1 : ((T.mul iRv).neg).mem (n1f a t) := mem_neg (mem_mul ht miR)
  have mn2 : ((((A.mul A).mul (iRv.mul iRv)).mul iRv).neg).mem (n2f a t) :=
    mem_neg (mem_mul (mem_mul ma2 miR2) miR)
  have mea := mem_mul he ma2
  have mq : ((Iz.c 1).add (((E.mul (A.mul A)).mul (iRv.mul iRv)).mul Iz.half)).mem (qf a e t) :=
    mem_add mem_one (mem_mul (mem_mul mea miR2) mem_half)
  have mq1 : ((((E.mul (A.mul A)).mul T).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).mem (q1f a e t) :=
    mem_neg (mem_mul (mem_mul mea ht) miR4)
  have mq2 : ((((E.mul (A.mul A)).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).add
      ((((Iz.c 4).mul (E.mul (A.mul A))).mul (T.mul T)).mul
        (((iRv.mul iRv).mul (iRv.mul iRv)).mul (iRv.mul iRv)))).mem (q2f a e t) :=
    mem_add (mem_neg (mem_mul mea miR4)) (mem_mul (mem_mul (mem_mul mem_four mea) mt2) (mem_mul miR4 miR2))
  have mg := mem_mul mn mq
  have mg1 := mem_add (mem_mul mn1 mq) (mem_mul mn mq1)
  have mg2 := mem_add (mem_add (mem_mul mn2 mq) (mem_mul mem_two (mem_mul mn1 mq1))) (mem_mul mn mq2)
  have mbt := mem_sub mem_one (mem_mul hb ht)
  exact mem_sub (mem_mul mbt (mem_add (mem_mul mem_two (mem_mul mg1 mg1)) (mem_mul mem_two (mem_mul mg mg2))))
    (mem_mul mem_four (mem_mul hb (mem_mul mg mg1)))

/-- the lower bounds `los` (from index `i`) hold piecewise for `f` -/
def losBound (f : ℝ → ℝ) (N : ℕ) : ℕ → List ℤ → Prop
  | _, [] => True
  | i, l :: ls => (∀ t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), vz l ≤ f t) ∧ losBound f N (i + 1) ls

lemma D64 : (D / 64 : ℤ) * 64 = D := by norm_num [D]

lemma vz_piece (i : ℕ) : vz ((i : ℤ) * (D / 64)) = (i : ℝ) / 64 := by
  unfold vz
  have h : ((D / 64 : ℤ) : ℝ) = (D : ℝ) / 64 := by
    have := D64
    have h' : ((D / 64 : ℤ) : ℝ) * 64 = (D : ℝ) := by exact_mod_cast this
    linarith
  push_cast
  rw [h]
  have := ne_of_gt D_pos
  field_simp

lemma mem_tpiece {i : ℕ} {t : ℝ} (ht : t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64)) : (tpiece 64 i).mem t := by
  unfold Iz.mem tpiece
  have h1 := vz_piece i
  have h2 := vz_piece (i + 1)
  push_cast at h2
  simp only [Nat.cast_ofNat] at h1 h2 ⊢
  constructor
  · rw [h1]; exact ht.1
  · rw [h2]; exact ht.2

theorem losOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), losOK 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (F2f a e b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [losOK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [losOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-! ## Trigonometric enclosures: rotations -/

lemma mem_zero : (Iz.pt 0).mem 0 := by simpa [vz] using mem_pt 0

lemma rot_sound {C S c s : Iz} {α β : ℝ} (hC : C.mem (Real.cos α)) (hS : S.mem (Real.sin α))
    (hc : c.mem (Real.cos β)) (hs : s.mem (Real.sin β)) :
    (rot C S c s).1.mem (Real.cos (α + β)) ∧ (rot C S c s).2.mem (Real.sin (α + β)) := by
  rw [Real.cos_add, Real.sin_add]
  exact ⟨mem_sub (mem_mul hC hc) (mem_mul hS hs), mem_add (mem_mul hS hc) (mem_mul hC hs)⟩

lemma zpow_sound {c s : Iz} {θ : ℝ} (hc : c.mem (Real.cos θ)) (hs : s.mem (Real.sin θ)) :
    ∀ k : ℕ, (zpow c s k).1.mem (Real.cos (k * θ)) ∧ (zpow c s k).2.mem (Real.sin (k * θ))
  | 0 => by
    simp only [zpow, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    exact ⟨mem_one, mem_zero⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := zpow_sound hc hs k
    rcases hz : zpow c s k with ⟨C, S⟩
    rw [hz] at h1 h2
    have h := rot_sound h1 h2 hc hs
    have e : (k : ℝ) * θ + θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [e] at h
    simp only [zpow, hz]
    exact h

/-- the row entries enclose `(cos, sin)(x j/N)` from index `j` on -/
def rowGood (x : ℝ) (N : ℕ) : ℕ → List (Iz × Iz) → Prop
  | _, [] => True
  | j, r :: rs => r.1.mem (Real.cos (x * ((j : ℝ) / N))) ∧ r.2.mem (Real.sin (x * ((j : ℝ) / N))) ∧
      rowGood x N (j + 1) rs

lemma rowAux_sound {c s : Iz} {x : ℝ} {N : ℕ} (hc : c.mem (Real.cos (x / N))) (hs : s.mem (Real.sin (x / N))) :
    ∀ (k j : ℕ) (C S : Iz), C.mem (Real.cos (x * ((j : ℝ) / N))) → S.mem (Real.sin (x * ((j : ℝ) / N))) →
      rowGood x N (j + 1) (rowAux c s k C S) ∧ (rowAux c s k C S).length = k
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | k + 1, j, C, S, hC, hS => by
    have h := rot_sound hC hS hc hs
    have e : x * ((j : ℝ) / N) + x / N = x * (((j + 1 : ℕ) : ℝ) / N) := by push_cast; ring
    rw [e] at h
    rcases hr : rot C S c s with ⟨C', S'⟩
    rw [hr] at h
    obtain ⟨ih1, ih2⟩ := rowAux_sound hc hs k (j + 1) C' S' h.1 h.2
    simp only [rowAux, hr]
    exact ⟨⟨h.1, h.2, ih1⟩, by simp [ih2]⟩

/-! ## Exact accumulations and the Abel identity -/

/-- `Σ_j d_j s(j)` (raw integers) over a list starting at index `j` -/
noncomputable def sumZ (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | j, d :: ds => (d : ℝ) * s j + sumZ s (j + 1) ds

lemma mem_smul {k : ℤ} {I : Iz} {y : ℝ} (h : I.mem y) : (smul k I).mem ((k : ℝ) * y) := by
  obtain ⟨h1, h2⟩ := h
  unfold smul Iz.mem vz at *
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hk'
  · have hk' : (k : ℝ) ≤ 0 := by push_neg at hk; exact_mod_cast hk.le
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h2 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h1 hk'

lemma accT_sound {x : ℝ} {N : ℕ} : ∀ (ds : List ℤ) (j : ℕ) (row : List (Iz × Iz)), rowGood x N j row →
    ds.length ≤ row.length →
    (accT j ds row).1.mem (sumZ (fun k => Real.sin (x * ((k : ℝ) / N))) j ds) ∧
    (accT j ds row).2.mem (sumZ (fun k => (k : ℝ) * Real.cos (x * ((k : ℝ) / N))) j ds)
  | [], j, row, _, _ => by
    cases row <;> exact ⟨mem_zero, mem_zero⟩
  | d :: ds, j, [], _, h => by simp at h
  | d :: ds, j, r :: rs, hg, h => by
    obtain ⟨hr1, hr2, hg'⟩ := hg
    have ih := accT_sound ds (j + 1) rs hg' (by simp at h; omega)
    rcases hacc : accT (j + 1) ds rs with ⟨T1, T2⟩
    rw [hacc] at ih
    simp only [accT, hacc]
    refine ⟨mem_add (mem_smul hr2) ih.1, ?_⟩
    have := mem_add (mem_smul (k := (j : ℤ) * d) hr1) ih.2
    simp only [sumZ]
    convert this using 2
    push_cast
    ring

/-- `Σ_i vz(l_i) (s(i+1) − s(i))` -/
noncomputable def sumW (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (s (i + 1) - s i) + sumW s (i + 1) ls

lemma abel (s : ℕ → ℝ) : ∀ (rest : List ℤ) (l : ℤ) (i : ℕ),
    sumW s i (l :: rest) = sumZ s (i + 1) (diffs (l :: rest)) / D - vz l * s i
  | [], l, i => by simp only [sumW, diffs, sumZ, vz]; ring
  | l' :: rest, l, i => by
    have ih := abel s rest l' (i + 1)
    simp only [sumW] at ih ⊢
    rw [ih]
    simp only [diffs, sumZ, vz]
    push_cast
    ring

lemma abel0 (s : ℕ → ℝ) (hs : s 0 = 0) (ls : List ℤ) : sumW s 0 ls = sumZ s 1 (diffs ls) / D := by
  cases ls with
  | nil => simp [sumW, diffs, sumZ]
  | cons l rest => rw [abel s rest l 0, hs]; ring

lemma sumZ_abs (s : ℕ → ℝ) (hs : ∀ k, |s k| ≤ 1) : ∀ (ds : List ℤ) (j : ℕ), |sumZ s j ds| ≤ (absL ds : ℝ)
  | [], j => by simp [sumZ, absL]
  | d :: ds, j => by
    simp only [sumZ, absL]
    push_cast
    have ih := sumZ_abs s hs ds (j + 1)
    have h1 : |(d : ℝ) * s j| ≤ |(d : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs j)
    calc |(d : ℝ) * s j + sumZ s (j + 1) ds| ≤ |(d : ℝ) * s j| + |sumZ s (j + 1) ds| := abs_add_le _ _
      _ ≤ |(d : ℝ)| + (absL ds : ℝ) := add_le_add h1 ih

lemma sumZ_const_mul (c : ℝ) (f : ℕ → ℝ) : ∀ (ds : List ℤ) (j : ℕ),
    sumZ (fun k => c * f k) j ds = c * sumZ f j ds
  | [], j => by simp [sumZ]
  | d :: ds, j => by simp only [sumZ]; rw [sumZ_const_mul c f ds (j + 1)]; ring

/-! ## The quadrature lower bound and the second-order ξ-step -/

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} (1 − cos ξt)` -/
noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))) + wsum ξ N (i + 1) ls

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} t sin ξt` -/
noncomputable def usum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (ξ * t)) + usum ξ N (i + 1) ls

/-- `Σ_i |vz(l_i)| (t_{i+1}³ − t_i³)/3` -/
noncomputable def lsum (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => |vz l| * (((((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3) / 3) + lsum N (i + 1) ls

lemma w_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, (1 - Real.cos (x * t)) = (t1 - t0) - (Real.sin (x * t1) - Real.sin (x * t0)) / x := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => t - Real.sin (x * t) / x) (1 - Real.cos (x * t)) t := by
    intro t _
    have h := ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).const_mul x).sin).div_const x))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma u_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, t * Real.sin (x * t) =
      -(t1 * Real.cos (x * t1) - t0 * Real.cos (x * t0)) / x + (Real.sin (x * t1) - Real.sin (x * t0)) / x ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => -(t * Real.cos (x * t)) / x + Real.sin (x * t) / x ^ 2)
      (t * Real.sin (x * t)) t := by
    intro t _
    have hc := ((hasDerivAt_id' t).const_mul x).cos
    have hs := ((hasDerivAt_id' t).const_mul x).sin
    have h := (((hasDerivAt_id' t).fun_mul hc).neg.div_const x).fun_add (hs.div_const (x ^ 2))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma piece_step (x d t0 t1 : ℝ) (h01 : t0 ≤ t1) :
    |(∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t))| ≤ d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
  have c1 : Continuous (fun t : ℝ => 1 - Real.cos ((x + d) * t)) := by fun_prop
  have c2 : Continuous (fun t : ℝ => 1 - Real.cos (x * t)) := by fun_prop
  have c3 : Continuous (fun t : ℝ => t * Real.sin (x * t)) := by fun_prop
  have i1 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos ((x + d) * t)) MeasureTheory.volume t0 t1 :=
    c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos (x * t)) MeasureTheory.volume t0 t1 := c2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => d * (t * Real.sin (x * t))) MeasureTheory.volume t0 t1 :=
    (c3.const_mul d).intervalIntegrable _ _
  have i23 : IntervalIntegrable (fun t : ℝ => (1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))
      MeasureTheory.volume t0 t1 := ((c2.add (c3.const_mul d))).intervalIntegrable _ _
  have hf : (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) =
      (fun t : ℝ => (1 - Real.cos ((x + d) * t)) - ((1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))) := by
    funext t; ring
  have hsub := intervalIntegral.integral_sub i1 i23
  have hadd := intervalIntegral.integral_add i2 i3
  have hcm : ∫ t in t0..t1, d * (t * Real.sin (x * t)) = d * ∫ t in t0..t1, t * Real.sin (x * t) :=
    intervalIntegral.integral_const_mul _ _
  have e : (∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t)) =
      ∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)) := by
    rw [hf, hsub, hadd, hcm]
  rw [e]
  have hcs : Continuous (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) := by
    fun_prop
  calc |∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))|
      ≤ ∫ t in t0..t1, |-(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))| :=
        intervalIntegral.abs_integral_le_integral_abs h01
    _ ≤ ∫ t in t0..t1, d ^ 2 / 2 * t ^ 2 := by
        apply intervalIntegral.integral_mono_on h01 (hcs.abs.intervalIntegrable t0 t1) (by
          apply Continuous.intervalIntegrable; fun_prop)
        intro t _
        rw [abs_neg]
        exact le_of_le_of_eq (cos_step x d t) (by ring)
    _ = d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        ring

lemma wsum_step (x d : ℝ) (N : ℕ) (hN : 0 < N) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x N i ls + d * usum x N i ls - d ^ 2 / 2 * lsum N i ls ≤ wsum (x + d) N i ls
  | [], i => by simp [wsum, usum, lsum]
  | l :: ls, i => by
    have ih := wsum_step x d N hN ls (i + 1)
    simp only [wsum, usum, lsum]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h01 : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := div_le_div_of_nonneg_right (by linarith) hN'.le
    have hp := piece_step x d ((i : ℝ) / N) (((i : ℝ) + 1) / N) h01
    set W1 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos ((x + d) * t))
    set W0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (x * t))
    set U0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (x * t)
    set E0 := (((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3
    have key : vz l * (W0 + d * U0) - |vz l| * (d ^ 2 / 2 * (E0 / 3)) ≤ vz l * W1 := by
      have h1 : |vz l * (W1 - (W0 + d * U0))| ≤ |vz l| * (d ^ 2 / 2 * (E0 / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le (vz l * (W1 - (W0 + d * U0)))
      nlinarith [h1, h2]
    nlinarith [key, ih]

/-- QUADRATURE: piecewise lower bounds give a lower bound of `∫ f (1 − cos ξt)` -/
lemma quad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) : ∀ (ls : List ℤ) (i : ℕ), i + ls.length = 64 →
    losBound f 64 i ls → wsum ξ 64 i ls ≤ ∫ t in ((i : ℝ) / 64)..1, f t * (1 - Real.cos (ξ * t))
  | [], i, hl, _ => by
    simp only [List.length_nil, add_zero] at hl
    subst hl
    simp [wsum]
  | l :: ls, i, hl, hb => by
    obtain ⟨hb1, hb2⟩ := hb
    simp only [List.length_cons] at hl
    have ih := quad f hf ξ ls (i + 1) (by omega) hb2
    simp only [wsum]
    have hc : Continuous (fun t => f t * (1 - Real.cos (ξ * t))) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((i : ℝ) + 1) / 64))
      (hc.intervalIntegrable _ _)]
    have e : ((i + 1 : ℕ) : ℝ) / 64 = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e] at ih
    have h01 : (i : ℝ) / 64 ≤ ((i : ℝ) + 1) / 64 := by linarith
    have hp : vz l * (∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))) ≤
        ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), f t * (1 - Real.cos (ξ * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      have h1 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
      have h2 := hb1 t (by simpa using ht)
      exact mul_le_mul_of_nonneg_right h2 h1
    linarith

/-! ## Closed forms of the sums in terms of the kernel accumulations -/

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma usum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    usum x 64 i ls = -(sumW (fun k => (k : ℝ) / 64 * Real.cos (x * ((k : ℝ) / 64))) i ls) / x +
      sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x ^ 2
  | [], i => by simp [usum, sumW]
  | l :: ls, i => by
    simp only [usum, sumW]
    rw [usum_closed x hx ls (i + 1), u_closed x _ _ hx]
    push_cast
    field_simp
    ring

lemma lsum_closed : ∀ (ls : List ℤ) (i : ℕ), lsum 64 i ls = (s3L i ls : ℝ) / (3 * 64 ^ 3 * D)
  | [], i => by simp [lsum, s3L]
  | l :: ls, i => by
    simp only [lsum, s3L]
    rw [lsum_closed ls (i + 1)]
    unfold vz
    push_cast
    rw [abs_div, abs_of_pos D_pos]
    field_simp
    try ring

/-! ## Per-centre soundness -/

lemma diffs_length : ∀ ls : List ℤ, (diffs ls).length = ls.length
  | [] => rfl
  | [_] => rfl
  | l :: l' :: ls => by simp only [diffs, List.length_cons, diffs_length (l' :: ls)]

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

/-- the kernel check at one centre `x = k/4` gives `W − B/4 − L/32 > 0` with `|U| ≤ B` -/
lemma centre_sound (los : List ℤ) (k : ℕ) (hk : 0 < k) (row : List (Iz × Iz))
    (hrow : rowGood ((k : ℝ) / 4) 64 1 row) (hlen : (diffs los).length ≤ row.length)
    (h : centreOK 64 los (k : ℤ) row = true) :
    ∃ B : ℝ, |usum ((k : ℝ) / 4) 64 0 los| ≤ B ∧
      0 < wsum ((k : ℝ) / 4) 64 0 los - B / 4 - lsum 64 0 los / 32 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < (k : ℝ) / 4 := div_pos hkr (by norm_num)
  obtain ⟨hT1, hT2⟩ := accT_sound (x := (k : ℝ) / 4) (N := 64) (diffs los) 1 row hrow hlen
  unfold centreOK at h
  rcases hp : accT 1 (diffs los) row with ⟨T1, T2⟩
  rw [hp] at hT1 hT2 h
  simp only [decide_eq_true_eq] at h
  obtain ⟨P, hP⟩ : ∃ P, P = sumZ (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / ((64 : ℕ) : ℝ)))) 1 (diffs los) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = sumZ (fun j : ℕ => (j : ℝ) * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / ((64 : ℕ) : ℝ)))) 1
      (diffs los) := ⟨_, rfl⟩
  rw [← hP] at hT1
  rw [← hQ] at hT2
  have hT1' : T1.mem P := hT1
  have hT2' : T2.mem Q := hT2
  have hPhi : P ≤ vz T1.hi := hT1'.2
  have hPa := abs_le_absUp hT1'
  have hQa := abs_le_absUp hT2'
  have hW : wsum ((k : ℝ) / 4) 64 0 los = vz (sumL los) / 64 - P / D / ((k : ℝ) / 4) := by
    rw [wsum_closed _ hx.ne' los 0, abel0 (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los, hP]
    push_cast; ring
  have hU : usum ((k : ℝ) / 4) 64 0 los = -((1 / 64) * Q / D) / ((k : ℝ) / 4) + P / D / ((k : ℝ) / 4) ^ 2 := by
    rw [usum_closed _ hx.ne' los 0,
      abel0 (fun j : ℕ => (j : ℝ) / 64 * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los,
      abel0 (fun j : ℕ => Real.sin ((k : ℝ) / 4 * ((j : ℝ) / 64))) (by simp) los]
    have htc : (fun j : ℕ => (j : ℝ) / 64 * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64))) =
        (fun j : ℕ => (1 / 64) * ((j : ℝ) * Real.cos ((k : ℝ) / 4 * ((j : ℝ) / 64)))) := by funext j; ring
    rw [htc, sumZ_const_mul, hP, hQ]
    push_cast; ring
  have hL := lsum_closed los 0
  have hD := D_pos
  set x : ℝ := (k : ℝ) / 4 with hxdef
  refine ⟨vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2), ?_, ?_⟩
  · rw [hU]
    have e1 : |-((1 / 64) * Q / D) / x| = |Q| / (64 * D * x) := by
      rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos hD, abs_of_pos hx]
      norm_num
      field_simp
    have e2 : |P / D / x ^ 2| = |P| / (D * x ^ 2) := by
      rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos (pow_pos hx 2)]
      field_simp
    calc |-((1 / 64) * Q / D) / x + P / D / x ^ 2| ≤ |-((1 / 64) * Q / D) / x| + |P / D / x ^ 2| := abs_add_le _ _
      _ = |Q| / (64 * D * x) + |P| / (D * x ^ 2) := by rw [e1, e2]
      _ ≤ vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2) := by
          gcongr
  · rw [hW, hL]
    have hint : (0 : ℝ) < ((96 * (64 : ℤ) ^ 2 * (k : ℤ) ^ 2 * D * sumL los - 384 * (64 : ℤ) ^ 3 * (k : ℤ) * T1.hi
      - 96 * (64 : ℤ) ^ 2 * (k : ℤ) * T2.absUp - 384 * (64 : ℤ) ^ 3 * T1.absUp - (k : ℤ) ^ 2 * D * s3L 0 los : ℤ) : ℝ) := by
      exact_mod_cast h
    have hden : (0 : ℝ) < 96 * 64 ^ 3 * (k : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos hkr 2)) (pow_pos D_pos 2)
    have hpos := div_pos hint hden
    have e : (((96 * (64 : ℤ) ^ 2 * (k : ℤ) ^ 2 * D * sumL los - 384 * (64 : ℤ) ^ 3 * (k : ℤ) * T1.hi
      - 96 * (64 : ℤ) ^ 2 * (k : ℤ) * T2.absUp - 384 * (64 : ℤ) ^ 3 * T1.absUp - (k : ℤ) ^ 2 * D * s3L 0 los : ℤ) : ℝ))
        / (96 * 64 ^ 3 * (k : ℝ) ^ 2 * (D : ℝ) ^ 2)
        = vz (sumL los) / 64 - vz T1.hi / D / x - (vz T2.absUp / (64 * D * x) + vz T1.absUp / (D * x ^ 2)) / 4
          - (s3L 0 los : ℝ) / (3 * 64 ^ 3 * D) / 32 := by
      have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkr
      rw [hxdef]; unfold vz; push_cast; field_simp; ring
    rw [e] at hpos
    have h1 : P / D / x ≤ vz T1.hi / D / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      exact div_le_div_of_nonneg_right hPhi hD.le
    linarith

/-! ## Base trigonometric values (`θ₀ = 1/256`) -/

lemma sin_enc (y lo hi : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hlo : lo ≤ y - y ^ 3 / 6 - y ^ 5 / 100)
    (hhi : y - y ^ 3 / 6 + y ^ 5 / 100 ≤ hi) : lo ≤ Real.sin y ∧ Real.sin y ≤ hi := by
  have h := Real.sin_bound (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  rw [abs_le, abs_of_pos hy0] at h
  constructor <;> linarith [h.1, h.2]

lemma cos_enc (y lo hi slo shi : ℝ) (hs : slo ≤ Real.sin (y / 2) ∧ Real.sin (y / 2) ≤ shi) (hslo : 0 ≤ slo)
    (hlo : lo ≤ 1 - 2 * shi ^ 2) (hhi : 1 - 2 * slo ^ 2 ≤ hi) : lo ≤ Real.cos y ∧ Real.cos y ≤ hi := by
  have hc : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (y / 2)
    have h2 := Real.sin_sq_add_cos_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h1
    linarith
  rw [hc]
  have hs0 : 0 ≤ Real.sin (y / 2) := le_trans hslo hs.1
  constructor
  · nlinarith [hs.2, hs0]
  · nlinarith [hs.1, hs0, hslo]

/-! ## Assembly: one `a`-cell -/

lemma memE (m : ℕ) (hm : 30 ≤ m) : Ebox.mem (1 / (m : ℝ)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Ebox vz
  constructor
  · simp only [Int.cast_zero, zero_div]; positivity
  · have h1 : 1 / (m : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hm'
    have h2 : (1 : ℝ) / 30 ≤ ((614891469123651721 : ℤ) : ℝ) / ((D : ℤ) : ℝ) := by norm_num [D]
    linarith

lemma memB (m : ℕ) (hm : 30 ≤ m) : Bbox.mem ((m : ℝ) / ((m : ℝ) + 1)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Bbox vz
  constructor
  · have h1 : (30 : ℝ) / 31 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : ((17851687813267308015 : ℤ) : ℝ) / ((D : ℤ) : ℝ) ≤ 30 / 31 := by norm_num [D]
    linarith
  · have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ((18446744073709551616 : ℤ) : ℝ) / ((D : ℤ) : ℝ) = 1 := by norm_num [D]
    linarith

lemma Fprof_eq (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    WDG234LC.Fprof m a t = FFf a (1 / (m : ℝ)) ((m : ℝ) / ((m : ℝ) + 1)) t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have hR : Real.sqrt (a * a + t * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hii : (Real.sqrt (a * a + t * t))⁻¹ * (Real.sqrt (a * a + t * t))⁻¹ = (a * a + t * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hu.le]
  unfold WDG234LC.Fprof WDG234LC.gprof FFf ggf nnf qf iR Rr cc
  rw [hii]
  simp only [sq]
  field_simp
  try ring

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

/-- the real content of `cellPre` + all centre checks: Lemma C on the cell, `ξ ≥ 3` -/
theorem cell_sound (cl : Cell) (hpre : cellPre 64 cl = true)
    (hcent : ∀ g : ℕ, g < cl.G → ∃ row : List (Iz × Iz), rowGood (((13 + 2 * g : ℕ) : ℝ) / 4) 64 1 row ∧
      (diffs cl.los).length ≤ row.length ∧ centreOK 64 cl.los ((13 + 2 * g : ℕ) : ℤ) row = true)
    (hA : 0 < vz cl.A.lo) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  intro m hm a ha ξ hξ
  have ha0 : 0 < a := lt_of_lt_of_le hA ha.1
  have hm0 : 0 < m := by omega
  unfold cellPre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨hlos, hsum⟩, htail⟩ := hpre
  obtain ⟨hlen, hbd⟩ := losOK_sound ha0 ha (memE m hm) (memB m hm) cl.los 0 hlos
  simp only [zero_add] at hlen
  set e := 1 / (m : ℝ)
  set b := (m : ℝ) / ((m : ℝ) + 1)
  have hquad : ∀ y : ℝ, wsum y 64 0 cl.los ≤ ∫ t in (0 : ℝ)..1, F2f a e b t * (1 - Real.cos (y * t)) := by
    intro y
    have := quad (F2f a e b) (cont_F2 ha0 e b) y cl.los 0 (by simpa using hlen) hbd
    simpa using this
  have hξ0 : 0 < ξ := by linarith
  -- positivity of the quadrature lower bound at ξ
  have hJ : 0 ≤ wsum ξ 64 0 cl.los := by
    rcases le_or_gt ((6 + (cl.G : ℝ)) / 2) ξ with hT | hT
    · -- tail
      rw [wsum_closed ξ hξ0.ne' cl.los 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) cl.los]
      have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _)
        (diffs cl.los) 1
      have htail' : (2 * 64 * absL (diffs cl.los) : ℝ) ≤ (sumL cl.los : ℝ) * (6 + (cl.G : ℝ)) := by
        exact_mod_cast htail
      have hD := D_pos
      have hsumpos : (0 : ℝ) < sumL cl.los := by exact_mod_cast hsum
      have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs cl.los) / D / ξ ≤
          (absL (diffs cl.los) : ℝ) / D / ξ := by
        apply div_le_div_of_nonneg_right _ hξ0.le
        exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
      have key : (absL (diffs cl.los) : ℝ) * 64 ≤ (sumL cl.los : ℝ) * ξ := by
        nlinarith [mul_le_mul_of_nonneg_left (show (6 + (cl.G : ℝ)) ≤ 2 * ξ by linarith) hsumpos.le]
      have h2 : (absL (diffs cl.los) : ℝ) / D / ξ ≤ vz (sumL cl.los) / 64 := by
        unfold vz
        rw [div_div, div_div, div_le_div_iff₀ (mul_pos hD hξ0) (mul_pos hD (by norm_num))]
        nlinarith [mul_le_mul_of_nonneg_right key hD.le]
      linarith
    · -- centre cell
      set g := ⌊2 * ξ - 6⌋₊ with hg
      have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
      have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
      have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
      have hgG : g < cl.G := by
        have : 2 * ξ - 6 < (cl.G : ℝ) := by linarith
        exact (Nat.floor_lt h2ξ).2 this
      obtain ⟨row, hrow, hrl, hc⟩ := hcent g hgG
      have hk0 : 0 < 13 + 2 * g := by omega
      obtain ⟨B, hB, hpos⟩ := centre_sound cl.los (13 + 2 * g) hk0 row hrow hrl hc
      set x : ℝ := ((13 + 2 * g : ℕ) : ℝ) / 4 with hxdef
      have hxg : x = (13 + 2 * (g : ℝ)) / 4 := by rw [hxdef]; push_cast; ring
      have hd : |ξ - x| ≤ 1 / 4 := by rw [abs_le, hxg]; constructor <;> linarith
      have hstep := wsum_step x (ξ - x) 64 (by norm_num) cl.los 0
      rw [show x + (ξ - x) = ξ by ring] at hstep
      have hl0 : 0 ≤ lsum 64 0 cl.los := by
        rw [lsum_closed]
        apply div_nonneg _ (mul_pos (by norm_num) D_pos).le
        exact_mod_cast s3L_nonneg 0 cl.los
      have hdu : -(B / 4) ≤ (ξ - x) * usum x 64 0 cl.los := by
        have := abs_mul (ξ - x) (usum x 64 0 cl.los)
        have h3 : |(ξ - x) * usum x 64 0 cl.los| ≤ 1 / 4 * B := by
          rw [abs_mul]; exact mul_le_mul hd hB (abs_nonneg _) (by norm_num)
        linarith [neg_abs_le ((ξ - x) * usum x 64 0 cl.los)]
      have hdd : (ξ - x) ^ 2 / 2 * lsum 64 0 cl.los ≤ lsum 64 0 cl.los / 32 := by
        have : (ξ - x) ^ 2 ≤ 1 / 16 := by
          have := sq_abs (ξ - x); nlinarith [abs_nonneg (ξ - x)]
        nlinarith
      linarith
  -- conclude via the IBP identity
  unfold WDG234LC.LemmaCcos
  have hF : (fun t => WDG234LC.Fprof m a t * Real.cos (ξ * t)) = (fun t => FFf a e b t * Real.cos (ξ * t)) := by
    funext t; rw [Fprof_eq m hm0 ha0 t]
  rw [hF]
  have hI := ibp_main ha0 e b hξ0.ne'
  have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * Real.cos (ξ * t) := by
    rw [hI]; exact le_trans hJ (hquad ξ)
  have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2

/-! ## Centres, groups of cells, covering of the window -/

lemma centres_sound (cells : List Cell) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → centres 64 cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ c' s' : Iz, c'.mem (Real.cos (((13 + 2 * (g + j) : ℕ) : ℝ) / 256)) ∧
        s'.mem (Real.sin (((13 + 2 * (g + j) : ℕ) : ℝ) / 256)) ∧
        ∀ cl ∈ cells, (decide (cl.G ≤ g + j) ||
          centreOK 64 cl.los (13 + 2 * ((g + j : ℕ) : ℤ)) (rowAux c' s' 64 (Iz.c 1) (Iz.pt 0))) = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [centres, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · refine ⟨c, s, by simpa using hc, by simpa using hs, ?_⟩
      intro cl hcl
      have := List.all_eq_true.1 h1 cl hcl
      simpa using this
    · have hr := rot_sound hc hs hz1 hz2
      have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
      rw [e] at hr
      rcases hrr : rot c s zc zs with ⟨c', s'⟩
      rw [hrr] at hr h2
      simp only at h2
      have ih := centres_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma losOK_len {A E B : Iz} : ∀ (ls : List ℤ) (i : ℕ), losOK 64 A E B i ls = true → i + ls.length = 64
  | [], i, h => by simp only [losOK, beq_iff_eq] at h; simpa using h
  | l :: ls, i, h => by
    simp only [losOK, Bool.and_eq_true] at h
    have := losOK_len ls (i + 1) h.2
    simp only [List.length_cons]; omega

/-- the whole group check gives Lemma C on every cell of the group (`ξ ≥ 3`) -/
theorem group_sound (GM : ℕ) (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List Cell) (h : groupOK 64 GM z0c z0s cells = true) (hG : ∀ cl ∈ cells, cl.G ≤ GM)
    (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) :
    ∀ cl ∈ cells, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  unfold groupOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpre, hcen⟩ := h
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 13
  rw [show ((13 : ℕ) : ℝ) * (1 / 256) = ((13 + 2 * 0 : ℕ) : ℝ) / 256 by norm_num] at h13
  rcases hrz : rot z0c z0s z0c z0s with ⟨zc, zs⟩
  rcases hzp : zpow z0c z0s 13 with ⟨c0, s0⟩
  rw [hrz] at hz
  rw [hzp] at h13
  rw [hrz, hzp] at hcen
  simp only at hcen
  have hC := centres_sound cells zc zs hz.1 hz.2 GM 0 c0 s0 h13.1 h13.2 hcen
  intro cl hcl
  apply cell_sound cl (List.all_eq_true.1 hpre cl hcl) _ (hA cl hcl)
  intro g hg
  obtain ⟨c', s', hc', hs', hall⟩ := hC g (lt_of_lt_of_le hg (hG cl hcl))
  have hcl' := hall cl hcl
  simp only [zero_add, Bool.or_eq_true, decide_eq_true_eq] at hcl'
  rcases hcl' with hle | hok
  · omega
  · have ex : ((13 + 2 * (0 + g) : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by
      push_cast; ring
    rw [ex] at hc' hs'
    have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_one
    have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_zero
    obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
    refine ⟨rowAux c' s' 64 (Iz.c 1) (Iz.pt 0), hrow, ?_, ?_⟩
    · rw [hlen, diffs_length]
      have hp := List.all_eq_true.1 hpre cl hcl
      unfold cellPre at hp
      simp only [Bool.and_eq_true] at hp
      have := losOK_len cl.los 0 hp.1.1
      omega
    · simpa [zero_add] using hok

/-- covering of `[vz p, vz q]` by consecutive cells -/
def coverOK : ℤ → ℤ → List Cell → Bool
  | p, q, [] => decide (q < p)
  | p, q, cl :: cls => decide (cl.A.lo ≤ p) && (decide (q ≤ cl.A.hi) || coverOK cl.A.hi q cls)

lemma coverOK_sound : ∀ (cls : List Cell) (p q : ℤ), coverOK p q cls = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ cl ∈ cls, cl.A.mem a
  | [], p, q, h, a, h1, h2 => by
    simp only [coverOK, decide_eq_true_eq] at h
    have := vz_le h.le
    have : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | cl :: cls, p, q, h, a, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, List.mem_cons_self .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', List.mem_cons_of_mem _ hm, hmem⟩

/-! ## Trig rows as verified data (computed once per file, shared by all cells) -/

/-- A table row with midpoint pairs at the original scale and a common radius. -/
structure TRow where
  r : ℤ
  ms : List (ℤ × ℤ)

def T32 : ℤ := 1099511627776

def TRow.ivs (R : TRow) : List (Iz × Iz) :=
  R.ms.map fun m => (⟨(m.1 - R.r) * T32, (m.1 + R.r) * T32⟩, ⟨(m.2 - R.r) * T32, (m.2 + R.r) * T32⟩)

/-- `I ⊆ J` -/
def Iz.sub? (I J : Iz) : Bool := decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)

/-- the computed row is contained in the data row, entrywise -/
def enclL : List (Iz × Iz) → List (Iz × Iz) → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.1.sub? q.1 && p.2.sub? q.2 && enclL ps qs
  | _, _ => false

/-- check of the table: row `g` encloses `rowAux` at `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)` -/
def rowsOK (N : ℕ) (zc zs : Iz) : Iz → Iz → List TRow → Bool
  | _, _, [] => true
  | c, s, R :: Rs => enclL (rowAux c s N (Iz.c 1) (Iz.pt 0)) R.ivs &&
      (match rot c s zc zs with
       | (c', s') => rowsOK N zc zs c' s' Rs)

/-- all centres with the table rows -/
def centresT (cells : List Cell) : ℕ → List TRow → Bool
  | _, [] => true
  | g, R :: Rs => (cells.all fun cl => decide (cl.G ≤ g) || centreOK 64 cl.los (13 + 2 * (g : ℤ)) R.ivs) &&
      centresT cells (g + 1) Rs

def groupT (cells : List Cell) (rows : List TRow) : Bool :=
  (cells.all fun cl => cellPre 64 cl && decide (cl.G ≤ rows.length)) && centresT cells 0 rows

/-! ## Soundness of the table route -/

lemma mem_of_sub {x : ℝ} {I J : Iz} (hI : I.mem x) (h : I.sub? J = true) : J.mem x := by
  unfold Iz.sub? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨le_trans (vz_le h.1) hI.1, le_trans hI.2 (vz_le h.2)⟩

lemma enclL_good {x : ℝ} {N : ℕ} : ∀ (comp data : List (Iz × Iz)) (j : ℕ), rowGood x N j comp →
    enclL comp data = true → rowGood x N j data ∧ data.length = comp.length
  | [], [], _, _, _ => ⟨trivial, rfl⟩
  | [], _ :: _, _, _, h => by simp [enclL] at h
  | _ :: _, [], _, _, h => by simp [enclL] at h
  | p :: ps, q :: qs, j, hg, h => by
    simp only [enclL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨ih1, ih2⟩ := enclL_good ps qs (j + 1) g3 h3
    exact ⟨⟨mem_of_sub g1 h1, mem_of_sub g2 h2, ih1⟩, by simp [ih2]⟩

/-- every table row from index `g` on is a good row of length 64 for its centre -/
def rowsGood : ℕ → List TRow → Prop
  | _, [] => True
  | g, R :: Rs => rowGood (((13 + 2 * g : ℕ) : ℝ) / 4) 64 1 R.ivs ∧ R.ivs.length = 64 ∧ rowsGood (g + 1) Rs

lemma rowsOK_sound (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256))) (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (Rs : List TRow) (g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → rowsOK 64 zc zs c s Rs = true → rowsGood g Rs
  | [], _, _, _, _, _, _ => trivial
  | R :: Rs, g, c, s, hc, hs, h => by
    simp only [rowsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
    have hc' := hc; have hs' := hs
    rw [ex] at hc' hs'
    have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_one
    have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
      simpa using mem_zero
    obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
    obtain ⟨hR1, hR2⟩ := enclL_good _ _ 1 hrow h1
    have hr := rot_sound hc hs hz1 hz2
    have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
    rw [e] at hr
    rcases hrr : rot c s zc zs with ⟨c', s'⟩
    rw [hrr] at hr h2
    simp only at h2
    exact ⟨hR1, by rw [hR2, hlen], rowsOK_sound zc zs hz1 hz2 Rs (g + 1) c' s' hr.1 hr.2 h2⟩

lemma centresT_sound (cells : List Cell) : ∀ (Rs : List TRow) (g : ℕ), rowsGood g Rs → centresT cells g Rs = true →
    ∀ cl ∈ cells, ∀ k : ℕ, k < Rs.length → g + k < cl.G → ∃ row : List (Iz × Iz),
      rowGood (((13 + 2 * (g + k) : ℕ) : ℝ) / 4) 64 1 row ∧ row.length = 64 ∧
      centreOK 64 cl.los ((13 + 2 * (g + k) : ℕ) : ℤ) row = true
  | [], _, _, _, _, _, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | R :: Rs, g, hg, h, cl, hcl, k, hk, hG => by
    simp only [centresT, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨gr1, gr2, gr3⟩ := hg
    rcases k with _ | k
    · have := List.all_eq_true.1 h1 cl hcl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with hle | hok
      · omega
      · refine ⟨R.ivs, by simpa using gr1, gr2, ?_⟩
        have e : ((13 + 2 * (g + 0) : ℕ) : ℤ) = 13 + 2 * (g : ℤ) := by push_cast; ring
        rw [e]; exact hok
    · simp only [List.length_cons] at hk
      obtain ⟨row, h3, h4, h5⟩ := centresT_sound cells Rs (g + 1) gr3 h2 cl hcl k (by omega) (by omega)
      refine ⟨row, ?_, h4, ?_⟩
      · rw [show g + (k + 1) = g + 1 + k by ring]; exact h3
      · rw [show g + (k + 1) = g + 1 + k by ring]; exact h5

/-- the table route: Lemma C on every cell of a group (`ξ ≥ 3`) -/
theorem groupT_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (rows : List TRow) (hrows : rowsOK 64 (rot z0c z0s z0c z0s).1 (rot z0c z0s z0c z0s).2
      (zpow z0c z0s 13).1 (zpow z0c z0s 13).2 rows = true)
    (cells : List Cell) (h : groupT cells rows = true) (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) :
    ∀ cl ∈ cells, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ → WDG234LC.LemmaCcos m a ξ := by
  unfold groupT at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpre, hcen⟩ := h
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 13
  rw [show ((13 : ℕ) : ℝ) * (1 / 256) = ((13 + 2 * 0 : ℕ) : ℝ) / 256 by norm_num] at h13
  have hRG := rowsOK_sound _ _ hz.1 hz.2 rows 0 _ _ h13.1 h13.2 hrows
  have hC := centresT_sound cells rows 0 hRG hcen
  intro cl hcl
  have hp := List.all_eq_true.1 hpre cl hcl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  apply cell_sound cl hp.1 _ (hA cl hcl)
  intro g hg
  obtain ⟨row, h1, h2, h3⟩ := hC cl hcl g (by omega) (by simpa using hg)
  refine ⟨row, by simpa using h1, ?_, by simpa using h3⟩
  rw [h2, diffs_length]
  have hpp := hp.1
  unfold cellPre at hpp
  simp only [Bool.and_eq_true] at hpp
  have := losOK_len cl.los 0 hpp.1.1
  omega

/-- Lemma C on the `a`-range `[lo, hi]` (piece of the window), `ξ ≥ 157/50` -/
def WinPart (lo hi : ℝ) : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, lo ≤ a → a ≤ hi → ∀ ξ : ℝ, 157 / 50 ≤ ξ → WDG234LC.LemmaCcos m a ξ

/-! ## Base trigonometric values for θ₀ = 1/256 -/
/-- Lift a midpoint and a nonnegative-weight radius coefficient to scaled endpoints. -/
def midIv (r : ℤ) (v : ℤ × ℤ) : Iz :=
  ⟨(v.1 - v.2 * r) * T32, (v.1 + v.2 * r) * T32⟩

lemma smul_midIv (z r : ℤ) (v : ℤ × ℤ) :
    smul z (midIv r v) = midIv r (z * v.1, |z| * v.2) := by
  by_cases h : 0 ≤ z
  · simp [smul, midIv, h, abs_of_nonneg h] <;> ring_nf <;> simp
  · simp [smul, midIv, h, abs_of_neg (lt_of_not_ge h)] <;> ring_nf <;> simp

lemma midIv_add (r : ℤ) (v w : ℤ × ℤ) :
    (midIv r v).add (midIv r w) = midIv r (v.1 + w.1, v.2 + w.2) := by
  simp [Iz.add, midIv] <;> ring_nf <;> simp

/-- Two integer midpoint dot products and the corresponding absolute weights. -/
def accMid : ℕ → List ℤ → List (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ)
  | _, [], _ => ((0, 0), (0, 0))
  | _, _ :: _, [] => ((0, 0), (0, 0))
  | j, d :: ds, m :: ms =>
      let a := accMid (j + 1) ds ms
      let e := (j : ℤ) * d
      ((d * m.2 + a.1.1, |d| + a.1.2), (e * m.1 + a.2.1, |e| + a.2.2))

theorem accT_mids (r : ℤ) : ∀ (j : ℕ) (ds : List ℤ) (ms : List (ℤ × ℤ)),
    accT j ds (ms.map (fun m => (midIv r (m.1, 1), midIv r (m.2, 1)))) =
      (midIv r (accMid j ds ms).1, midIv r (accMid j ds ms).2)
  | _, [], _ => by simp [accT, accMid, midIv, Iz.pt]
  | _, _ :: _, [] => by simp [accT, accMid, midIv, Iz.pt]
  | j, d :: ds, m :: ms => by
      simp only [List.map_cons, accT, accT_mids, accMid, smul_midIv, midIv_add, mul_one]

def centreOKMid (N : ℕ) (los : List ℤ) (k : ℤ) (row : TRow) : Bool :=
  let m := accMid 1 (diffs los) row.ms
  let T1 := midIv row.r m.1
  let T2 := midIv row.r m.2
  decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

theorem centreOKMid_eq (N : ℕ) (los : List ℤ) (k : ℤ) (row : TRow) :
    centreOKMid N los k row = centreOK N los k row.ivs := by
  have h : row.ivs = row.ms.map (fun m => (midIv row.r (m.1, 1), midIv row.r (m.2, 1))) := by
    simp [TRow.ivs, midIv]
  unfold centreOKMid centreOK
  rw [h, accT_mids]

def centresMid (cells : List Cell) : ℕ → List TRow → Bool
  | _, [] => true
  | g, r :: rs => (cells.all fun cl => decide (cl.G ≤ g) || centreOKMid 64 cl.los (13 + 2 * (g : ℤ)) r) &&
      centresMid cells (g + 1) rs

theorem centresMid_eq (cells : List Cell) : ∀ (g : ℕ) (rows : List TRow),
    centresMid cells g rows = centresT cells g rows
  | _, [] => rfl
  | g, r :: rs => by rw [centresMid, centresT, centresMid_eq]; simp only [centreOKMid_eq]

def advanceRows (zc zs : Iz) : ℕ → Iz → Iz → Iz × Iz
  | 0, c, s => (c, s)
  | n + 1, c, s =>
      let q := rot c s zc zs
      advanceRows zc zs n q.1 q.2

theorem rowsOK_append (N : ℕ) (zc zs : Iz) (l r : List TRow) (c s : Iz) :
    rowsOK N zc zs c s (l ++ r) =
      (rowsOK N zc zs c s l &&
        rowsOK N zc zs (advanceRows zc zs l.length c s).1 (advanceRows zc zs l.length c s).2 r) := by
  induction l generalizing c s with
  | nil => simp [rowsOK, advanceRows]
  | cons row l ih =>
      cases h : rot c s zc zs with
      | mk u v => simp [rowsOK, advanceRows, h, ih, Bool.and_assoc]

def groupMid (cells : List Cell) (rows : List TRow) : Bool :=
  (cells.all fun cl => cellPre 64 cl && decide (cl.G ≤ rows.length)) && centresMid cells 0 rows

theorem groupMid_eq (cells : List Cell) (rows : List TRow) :
    groupMid cells rows = groupT cells rows := by
  unfold groupMid groupT
  rw [centresMid_eq]

def z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sin : z0s.mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0s.lo) (vz z0s.hi) (by norm_num) (by norm_num)
    (by simp only [z0s, vz, D]; norm_num) (by simp only [z0s, vz, D]; norm_num)
  exact h
lemma base_cos : z0c.mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0c.lo) (vz z0c.hi) _ _ hs (by norm_num)
    (by simp only [z0c, vz, D]; norm_num) (by simp only [z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
/-- a data pair from two offset natural numbers (fast to elaborate). -/
def rowP (A B : ℕ) : ℤ × ℤ := ((A : ℤ) - 16777216, (B : ℤ) - 16777216)
def rowsW_row0 : TRow := ⟨2, [rowP 33532804 17628817, rowP 33467978 18478224, rowP 33360120 19323244, rowP 33209508 20161701, rowP 33016531 20991432, rowP 32781685 21810298, rowP 32505578 22616187, rowP 32188920 23407023, rowP 31832527 24180766, rowP 31437320 24935421, rowP 31004316 25669043, rowP 30534632 26379740, rowP 30029478 27065680, rowP 29490158 27725095, rowP 28918062 28356284, rowP 28314665 28957620, rowP 27681522 29527552, rowP 27020265 30064612, rowP 26332600 30567415, rowP 25620300 31034664, rowP 24885200 31465155, rowP 24129197 31857777, rowP 23354239 32211519, rowP 22562324 32525469, rowP 21755494 32798817, rowP 20935830 33030858, rowP 20105443 33220995, rowP 19266476 33368736, rowP 18421091 33473702, rowP 17571468 33535621, rowP 16719797 33554333, rowP 15868274 33529791, rowP 15019095 33462059, rowP 14174448 33351309, rowP 13336512 33197829, rowP 12507446 33002013, rowP 11689389 32764366, rowP 10884449 32485502, rowP 10094701 32166140, rowP 9322183 31807101, rowP 8568885 31409313, rowP 7836749 30973801, rowP 7127664 30501687, rowP 6443456 29994189, rowP 5785891 29452616, rowP 5156664 28878363, rowP 4557397 28272911, rowP 3989634 27637821, rowP 3454841 26974730, rowP 2954394 26285348, rowP 2489586 25571453, rowP 2061613 24834885, rowP 1671581 24077542, rowP 1320493 23301378, rowP 1009255 22508393, rowP 738670 21700633, rowP 509435 20880179, rowP 322142 20049146, rowP 177273 19209678, rowP 75201 18363939, rowP 16190 17514109, rowP 393 16662379, rowP 27848 15810945, rowP 98487 14962002]⟩
def rowsW_row1 : TRow := ⟨2, [rowP 33525640 17759693, rowP 33439363 18738799, rowP 33295898 19711171, rowP 33095737 20673474, rowP 32839567 21622404, rowP 32528266 22554704, rowP 32162905 23467174, rowP 31744735 24356683, rowP 31275194 25220177, rowP 30755892 26054693, rowP 30188611 26857366, rowP 29575300 27625442, rowP 28918062 28356284, rowP 28219154 29047383, rowP 27480975 29696369, rowP 26706057 30301012, rowP 25897061 30859239, rowP 25056764 31369133, rowP 24188049 31828944, rowP 23293899 32237093, rowP 22377381 32592181, rowP 21441643 32892987, rowP 20489895 33138480, rowP 19525404 33327818, rowP 18551481 33460349, rowP 17571468 33535621, rowP 16588729 33553373, rowP 15606637 33513545, rowP 14628562 33416274, rowP 13657862 33261894, rowP 12697869 33050934, rowP 11751877 32784119, rowP 10823133 32462364, rowP 9914825 32086774, rowP 9030071 31658638, rowP 8171906 31179425, rowP 7343278 30650780, rowP 6547028 30074518, rowP 5785891 29452616, rowP 5062480 28787209, rowP 4379276 28080581, rowP 3738624 27335156, rowP 3142725 26553495, rowP 2593622 25738279, rowP 2093201 24892306, rowP 1643179 24018480, rowP 1245101 23119801, rowP 900332 22199352, rowP 610058 21260293, rowP 375272 20305847, rowP 196783 19339290, rowP 75201 18363939, rowP 10945 17383142, rowP 4235 16400266, rowP 55093 15418683, rowP 163347 14441763, rowP 328623 13472859, rowP 550354 12515296, rowP 827781 11572362, rowP 1159949 10647291, rowP 1545720 9743260, rowP 1983769 8863372, rowP 2472593 8010645, rowP 3010514 7188008]⟩
def rowsW_row2 : TRow := ⟨2, [rowP 33517453 17890509, rowP 33406681 18998895, rowP 33222603 20097487, rowP 32966031 21181443, rowP 32638097 22245984, rowP 32240244 23286418, rowP 31774228 24298159, rowP 31242103 25276745, rowP 30646214 26217865, rowP 29989188 27117368, rowP 29273922 27971290, rowP 28503567 28775867, rowP 27681522 29527552, rowP 26811408 30223031, rowP 25897061 30859239, rowP 24942513 31433371, rowP 23951971 31942896, rowP 22929801 32385568, rowP 21880510 32759436, rowP 20808722 33062851, rowP 19719163 33294477, rowP 18616636 33453291, rowP 17505999 33538595, rowP 16392151 33550012, rowP 15279999 33487491, rowP 14174448 33351309, rowP 13080370 33142065, rowP 12002588 32860683, rowP 10945854 32508401, rowP 9914825 32086774, rowP 8914047 31597660, rowP 7947932 31043214, rowP 7020737 30425882, rowP 6136550 29748384, rowP 5299269 29013707, rowP 4512585 28225089, rowP 3779966 27386008, rowP 3104640 26500161, rowP 2489586 25571453, rowP 1937514 24603979, rowP 1450858 23602004, rowP 1031763 22569943, rowP 682076 21512347, rowP 403340 20433878, rowP 196783 19339290, rowP 63315 18233407, rowP 3524 17121106, rowP 17675 16007289, rowP 105705 14896865, rowP 267226 13794731, rowP 501525 12705743, rowP 807571 11634704, rowP 1184013 10586333, rowP 1629193 9565253, rowP 2141148 8575965, rowP 2717621 7622829, rowP 3356072 6710047, rowP 4053685 5841643, rowP 4807385 5021445, rowP 5613851 4253068, rowP 6469526 3539900, rowP 7370640 2885084, rowP 8313219 2291507, rowP 9293109 1761786]⟩
def rowsW_row3 : TRow := ⟨2, [rowP 33508245 18021257, rowP 33369939 19258448, rowP 33140275 20481978, rowP 32820518 21685111, rowP 32412428 22861220, rowP 31918252 24003832, rowP 31340711 25106655, rowP 30682986 26163617, rowP 29948696 27168898, rowP 29141886 28116964, rowP 28266997 29002595, rowP 27328847 29820913, rowP 26332600 30567415, rowP 25283743 31237989, rowP 24188049 31828944, rowP 23051553 32337025, rowP 21880510 32759436, rowP 20681369 33093850, rowP 19460732 33338427, rowP 18225321 33491819, rowP 16981936 33553182, rowP 15737424 33522179, rowP 14498636 33398980, rowP 13272395 33184263, rowP 12065451 32879211, rowP 10884449 32485502, rowP 9735892 32005306, rowP 8626104 31441265, rowP 7561195 30796486, rowP 6547028 30074518, rowP 5589188 29279336, rowP 4692948 28415319, rowP 3863243 27487224, rowP 3104640 26500161, rowP 2421318 25459564, rowP 1817037 24371163, rowP 1295126 23240950, rowP 858457 22075149, rowP 509435 20880179, rowP 249982 19662617, rowP 81527 18429169, rowP 4996 17186625, rowP 20811 15941828, rowP 128885 14701629, rowP 328623 13472859, rowP 618925 12262282, rowP 998193 11076564, rowP 1464339 9922233, rowP 2014795 8805645, rowP 2646533 7732948, rowP 3356072 6710047, rowP 4139506 5742575, rowP 4992523 4835859, rowP 5910425 3994891, rowP 6888158 3224300, rowP 7920339 2528331, rowP 9001285 1910814, rowP 10125045 1375151, rowP 11285431 924289, rowP 12476054 560712, rowP 13690359 286421, rowP 14921660 102927, rowP 16163177 11240, rowP 17408075 11865]⟩
def rowsW_row4 : TRow := ⟨2, [rowP 33498015 18151929, rowP 33329146 19517396, rowP 33048958 20864435, rowP 32659338 22183986, rowP 32162905 23467174, rowP 31562997 24705371, rowP 30863650 25890247, rowP 30069567 27013835, rowP 29186087 28068578, rowP 28219154 29047383, rowP 27175270 29943667, rowP 26061455 30751401, rowP 24885200 31465155, rowP 23654417 32080126, rowP 22377381 32592181, rowP 21062683 32997873, rowP 19719163 33294477, rowP 18355858 33479996, rowP 16981936 33553182, rowP 15606637 33513545, rowP 14239210 33361350, rowP 12888853 33097620, rowP 11564646 32724130, rowP 10275495 32243392, rowP 9030071 31658638, rowP 7836749 30973801, rowP 6703555 30193487, rowP 5638110 29322944, rowP 4647579 28368026, rowP 3738624 27335156, rowP 2917359 26231281, rowP 2189306 25063823, rowP 1559361 23840635, rowP 1031763 22569943, rowP 610058 21260293, rowP 297082 19920492, rowP 94942 18559552, rowP 4996 17186625, rowP 27848 15810945, rowP 163347 14441763, rowP 410579 13088288, rowP 767883 11759622, rowP 1232855 10464702, rowP 1802368 9212235, rowP 2472593 8010645, rowP 3239021 6868014, rowP 4096499 5792025, rowP 5039259 4789916, rowP 6060960 3868426, rowP 7154732 3033752, rowP 8313219 2291507, rowP 9528629 1646684, rowP 10792789 1103619, rowP 12097196 665965, rowP 13433078 336664, rowP 14791450 117932, rowP 16163177 11240, rowP 17539034 17305, rowP 18909767 136086, rowP 20266158 366784, rowP 21599085 707849, rowP 22899583 1156985, rowP 24158906 1711173, rowP 25368584 2366686]⟩
def rowsW_row5 : TRow := ⟨3, [rowP 33486765 18282516, rowP 33284311 19775675, rowP 32948704 21244647, rowP 32482649 22677582, rowP 31889908 24062922, rowP 31175260 25389492, rowP 30344470 26646591, rowP 29404241 27824079, rowP 28362156 28912459, rowP 27226622 29902949, rowP 26006798 30787561, rowP 24712523 31559159, rowP 23354239 32211519, rowP 21942901 32739379, rowP 20489895 33138480, rowP 19006940 33405604, rowP 17505999 33538595, rowP 15999180 33536381, rowP 14498636 33398980, rowP 13016473 33127500, rowP 11564646 32724130, rowP 10154865 32192126, rowP 8798504 31535777, rowP 7506502 30760379, rowP 6289283 29872186, rowP 5156664 28878363, rowP 4117782 27786926, rowP 3181017 26606680, rowP 2353926 25347145, rowP 1643179 24018480, rowP 1054511 22631404, rowP 592669 21197106, rowP 261380 19727154, rowP 63315 18233407, rowP 72 16727914, rowP 72162 15222818, rowP 279002 13730261, rowP 618925 12262282, rowP 1089188 10830723, rowP 1685998 9447131, rowP 2404541 8122666, rowP 3239021 6868014, rowP 4182707 5693294, rowP 5227985 4607981, rowP 6366425 3620832, rowP 7588844 2739808, rowP 8885380 1972017, rowP 10245575 1323651, rowP 11658458 799941, rowP 13112631 405111, rowP 14596365 142347, rowP 16097690 13767, rowP 17604496 20408, rowP 19104629 162219, rowP 20585989 438053, rowP 22036624 845687, rowP 23444835 1381832, rowP 24799262 2042164, rowP 26088979 2821355, rowP 27303583 3713121, rowP 28433277 4710269, rowP 29468947 5804753, rowP 30402240 6987747, rowP 31225627 8249708]⟩
def rowsW_row6 : TRow := ⟨2, [rowP 33474495 18413013, rowP 33235447 20033222, rowP 32839567 21622404, rowP 32290625 23165416, rowP 31593853 24647553, rowP 30755892 26054693, rowP 29784725 27373426, rowP 28689607 28591186, rowP 27480975 29696369, rowP 26170344 30678443, rowP 24770205 31528049, rowP 23293899 32237093, rowP 21755494 32798817, rowP 20169651 33207868, rowP 18551481 33460349, rowP 16916403 33553854, rowP 15279999 33487491, rowP 13657862 33261894, rowP 12065451 32879211, rowP 10517938 32343089, rowP 9030071 31658638, rowP 7616028 30832379, rowP 6289283 29872186, rowP 5062480 28787209, rowP 3947308 27587787, rowP 2954394 26285348, rowP 2093201 24892306, rowP 1371934 23421933, rowP 797466 21888242, rowP 375272 20305847, rowP 109375 18689827, rowP 2309 17055581, rowP 55093 15418683, rowP 267226 13794731, rowP 636685 12199199, rowP 1159949 10647291, rowP 1832033 9153797, rowP 2646533 7732948, rowP 3595685 6398283, rowP 4670447 5162520, rowP 5860577 4037436, rowP 7154732 3033752, rowP 8540582 2161031, rowP 10004921 1427590, rowP 11533793 840418, rowP 13112631 405111, rowP 14726390 125816, rowP 16359691 5196, rowP 17996971 44398, rowP 19622627 243051, rowP 21221169 599260, rowP 22777364 1109631, rowP 24276383 1769302, rowP 25703940 2571986, rowP 27046434 3510033, rowP 28291070 4574506, rowP 29425989 5755260, rowP 30440376 7041045, rowP 31324564 8419607, rowP 32070128 9877810, rowP 32669963 11401758, rowP 33118354 12976931, rowP 33411027 14588316, rowP 33545194 16220561]⟩
def rowsW_row7 : TRow := ⟨2, [rowP 33461206 18543409, rowP 33182565 20289974, rowP 32721606 21997500, rowP 32083452 23647012, rowP 31275194 25220177, rowP 30305815 26699513, rowP 29186087 28068578, rowP 27928456 29312159, rowP 26546897 30416435, rowP 25056764 31369133, rowP 23474618 32159666, rowP 21818041 32779248, rowP 20105443 33220995, rowP 18355858 33479996, rowP 16588729 33553373, rowP 14823694 33440310, rowP 13080370 33142065, rowP 11378130 32661952, rowP 9735892 32005306, rowP 8171906 31179425, rowP 6703555 30193487, rowP 5347155 29058449, rowP 4117782 27786926, rowP 3029098 26393048, rowP 2093201 24892306, rowP 1320493 23301378, rowP 719560 21637945, rowP 297082 19920492, rowP 57754 18168108, rowP 4235 16400266, rowP 137119 14636613, rowP 454931 12896749, rowP 954139 11200011, rowP 1629193 9565253, rowP 2472593 8010645, rowP 3474965 6553463, rowP 4625170 5209901, rowP 5910425 3994891, rowP 7316446 2921935, rowP 8827608 2002957, rowP 10427116 1248171, rowP 12097196 665965, rowP 13819286 262809, rowP 15574249 43183, rowP 17342581 9528, rowP 19104629 162219, rowP 20840813 499557, rowP 22531836 1017795, rowP 24158906 1711173, rowP 25703940 2571986, rowP 27149769 3590665, rowP 28480324 4755892, rowP 29680819 6054716, rowP 30737911 7472702, rowP 31639853 8994093, rowP 32376621 10601981, rowP 32940028 12278496, rowP 33323811 14005007, rowP 33523707 15762326, rowP 33537493 17530925, rowP 33365016 19291147, rowP 33008193 21023431, rowP 32470990 22708525, rowP 31759376 24327702]⟩
def rowsW_row8 : TRow := ⟨3, [rowP 33446899 18673697, rowP 33125678 20545868, rowP 32594888 22369729, rowP 31861333 24121900, rowP 30934415 25779920, rowP 29826017 27322535, rowP 28550348 28729970, rowP 27123759 29984184, rowP 25564539 31069098, rowP 23892675 31970806, rowP 22129599 32677749, rowP 20297911 33180864, rowP 18421091 33473702, rowP 16523198 33552508, rowP 14628562 33416274, rowP 12761469 33066745, rowP 10945854 32508401, rowP 9204991 31748401, rowP 7561195 30796486, rowP 6035538 29664859, rowP 4647579 28368026, rowP 3415108 26922612, rowP 2353926 25347145, rowP 1477634 23661820, rowP 797466 21888242, rowP 322142 20049146, rowP 57754 18168108, rowP 7691 16269240, rowP 172596 14376883, rowP 550354 12515296, rowP 1136123 10708343, rowP 1922394 8979186, rowP 2899088 7349991, rowP 4053685 5841643, rowP 5371383 4473478, rowP 6835292 3263033, rowP 8426646 2225825, rowP 10125045 1375151, rowP 11908718 721914, rowP 13754799 274489, rowP 15639625 38611, rowP 17539034 17305, rowP 19428676 210842, rowP 21284330 616742, rowP 23082208 1229803, rowP 24799262 2042164, rowP 26413482 3043413, rowP 27904176 4220714, rowP 29252234 5558977, rowP 30440376 7041045, rowP 31453371 8647920, rowP 32278233 10359004, rowP 32904389 12152363, rowP 33323811 14005007, rowP 33531125 15893188, rowP 33523671 17792701, rowP 33301545 19679197, rowP 32867596 21528493, rowP 32227385 23316882, rowP 31389119 25021440, rowP 30363545 26620316, rowP 29163809 28093014, rowP 27805289 29420655, rowP 26305402 30586221]⟩
def rowsW_row9 : TRow := ⟨2, [rowP 33431574 18803870, rowP 33064800 20800842, rowP 32459481 22738886, rowP 31624484 24589616, rowP 30572036 26325927, rowP 29317553 27922390, rowP 27879406 29355623, rowP 26278660 30604635, rowP 24538757 31651134, rowP 22685180 32479793, rowP 20745076 33078475, rowP 18746860 33438412, rowP 16719797 33554333, rowP 14693575 33424540, rowP 12697869 33050934, rowP 10761909 32438986, rowP 8914047 31597660, rowP 7181348 30539276, rowP 5589188 29279336, rowP 4160885 27836293, rowP 2917359 26231281, rowP 1876821 24487806, rowP 1054511 22631404, rowP 462472 20689263, rowP 109375 18689827, rowP 393 16662379, rowP 137119 14636613, rowP 517554 12642198, rowP 1136123 10708343, rowP 1983769 8863372, rowP 3048077 7134305, rowP 4313458 5546466, rowP 5761381 4123111, rowP 7370640 2885084, rowP 9117665 1850519, rowP 10976871 1034567, rowP 12921027 449179, rowP 14921660 102927, rowP 16949469 884, rowP 18974755 144543, rowP 20967857 531801, rowP 22899583 1156985, rowP 24741642 2010940, rowP 26467056 3081159, rowP 28050555 4351968, rowP 29468947 5804753, rowP 30701459 7418240, rowP 31730039 9168795, rowP 32539623 11030782, rowP 33118354 12976931, rowP 33457757 14978737, rowP 33552859 17006883, rowP 33402270 19031666, rowP 33008193 21023431, rowP 32376401 22953006, rowP 31516147 24792132, rowP 30440029 26513873, rowP 29163809 28093014, rowP 27706177 29506425, rowP 26088482 30733407, rowP 24334416 31755990, rowP 22469669 32559197, rowP 20521552 33131265, rowP 18518596 33463814]⟩
def rowsW_row10 : TRow := ⟨3, [rowP 33415232 18933919, rowP 32999945 21054834, rowP 32315460 23104768, rowP 31373137 25049703, rowP 30188611 26857366, rowP 28781540 28497761, rowP 27175270 29943667, rowP 25396457 31171091, rowP 23474618 32159666, rowP 21441643 32892987, rowP 19331267 33358886, rowP 17178510 33549632, rowP 15019095 33462059, rowP 12888853 33097620, rowP 10823133 32462364, rowP 8856215 31566831, rowP 7020737 30425882, rowP 5347155 29058449, rowP 3863243 27487224, rowP 2593622 25738279, rowP 1559361 23840635, rowP 777623 21825782, rowP 261380 19727154, rowP 19197 17579576, rowP 55093 15418683, rowP 368474 13280334, rowP 954139 11200011, rowP 1802368 9212235, rowP 2899088 7349991, rowP 4226099 5644181, rowP 5761381 4123111, rowP 7479458 2812020, rowP 9351820 1732666, rowP 11347398 902958, rowP 13433078 336664, rowP 15574249 43183, rowP 17735382 27383, rowP 19880616 289527, rowP 21974352 825264, rowP 23981848 1625706, rowP 25869791 2677569, rowP 27606854 3963399, rowP 29164212 5461859, rowP 30516022 7148084, rowP 31639853 8994093, rowP 32517056 10969255, rowP 33133074 13040792, rowP 33477687 15174331, rowP 33545174 17334468, rowP 33334418 19485358, rowP 32848913 21591309, rowP 32096718 23617377, rowP 31090314 25529940, rowP 29846401 27297261, rowP 28385620 28890015, rowP 26732211 30281772, rowP 24913611 31449436, rowP 22959997 32373632, rowP 20903787 33039023, rowP 18779101 33434569, rowP 16621196 33553706, rowP 14465880 33394457, rowP 12348918 32959464, rowP 10305439 32255946]⟩
def rowsW_row11 : TRow := ⟨3, [rowP 33397876 19063836, rowP 32931130 21307782, rowP 32162905 23467174, rowP 31107538 25501712, rowP 29784725 27373426, rowP 28219154 29047383, rowP 26440043 30492343, rowP 24480596 31681339, rowP 22377381 32592181, rowP 20169651 33207868, rowP 17898608 33516912, rowP 15606637 33513545, rowP 13336512 33197829, rowP 11130600 32575656, rowP 9030071 31658638, rowP 7074126 30463889, rowP 5299269 29013707, rowP 3738624 27335156, rowP 2421318 25459564, rowP 1371934 23421933, rowP 610058 21260293, rowP 149908 19014985, rowP 72 16727914, rowP 163347 14441763, rowP 636685 12199199, rowP 1411252 10042073, rowP 2472593 8010645, rowP 3800900 6142827, rowP 5371383 4473478, rowP 7154732 3033752, rowP 9117665 1850519, rowP 11223548 945862, rowP 13433078 336664, rowP 15705019 34295, rowP 17996971 44398, rowP 20266158 366784, rowP 22470232 995437, rowP 24568057 1918623, rowP 26520483 3119114, rowP 28291070 4574506, rowP 29846776 6257635, rowP 31158565 8137091, rowP 32201957 10177796, rowP 32957478 12341666, rowP 33411027 14588316, rowP 33554142 16875818, rowP 33384150 19161479, rowP 32904224 21402643, rowP 32123321 23557483, rowP 31056015 25585783, rowP 29722225 27449690, rowP 28146843 29114417, rowP 26359271 30548896, rowP 24392869 31726356, rowP 22284338 32624820, rowP 20073027 33227523, rowP 17800207 33523214, rowP 15508295 33506376, rowP 13240064 33177323, rowP 11037848 32542197, rowP 8942744 31612850, rowP 6993855 30406626, rowP 5227552 28946038, rowP 3676799 27258344]⟩
def rowsW_row12 : TRow := ⟨3, [rowP 33379504 19193614, rowP 32858371 21559624, rowP 32001897 23825906, rowP 30827945 25945202, rowP 29360993 27873319, rowP 27631632 29570050, rowP 25675925 31000012, rowP 23534654 32133387, rowP 21252470 32946541, rowP 18876964 33422516, rowP 16457672 33551388, rowP 14045043 33330469, rowP 11689389 32764366, rowP 9439830 31864884, rowP 7343278 30650780, rowP 5443450 29147371, rowP 3779966 27386008, rowP 2387512 25403420, rowP 1295126 23240950, rowP 525587 20943693, rowP 94942 18559552, rowP 12172 16138245, rowP 279002 13730261, rowP 889869 11385816, rowP 1832033 9153797, rowP 3085849 7080749, rowP 4625170 5209901, rowP 6417897 3580265, rowP 8426646 2225825, rowP 10609529 1174824, rowP 12921027 449179, rowP 15312937 64021, rowP 17735382 27383, rowP 20137846 340028, rowP 22470232 995437, rowP 24683901 1979942, rowP 26732692 3273014, rowP 28573883 4847688, rowP 30169078 6671129, rowP 31485014 8705310, rowP 32494248 10907815, rowP 33175736 13232714, rowP 33515267 15631527, rowP 33505760 18054230, rowP 33147414 20450304, rowP 32447701 22769783, rowP 31421212 24964300, rowP 30089353 26988091, rowP 28479896 28798956, rowP 26626404 30359132, rowP 24567528 31636085, rowP 22346200 32603187, rowP 20008743 33240271, rowP 17603899 33534052, rowP 15181816 33478403, rowP 12793002 33074486, rowP 10487271 32330722, rowP 8312703 31262622, rowP 6314645 29892459, rowP 4534763 28248804, rowP 3010172 26365933, rowP 1772665 24283108, rowP 848046 22043764, rowP 255597 19694597]⟩
def rowsW_row13 : TRow := ⟨3, [rowP 33360120 19323244, rowP 32781685 21810298, rowP 31832527 24180766, rowP 30534632 26379740, rowP 28918062 28356284, rowP 27020265 30064612, rowP 24885200 31465155, rowP 22562324 32525469, rowP 20105443 33220995, rowP 17571468 33535621, rowP 15019095 33462059, rowP 12507446 33002013, rowP 10094701 32166140, rowP 7836749 30973801, rowP 5785891 29452616, rowP 3989634 27637821, rowP 2489586 25571453, rowP 1320493 23301378, rowP 509435 20880179, rowP 75201 18363939, rowP 27848 15810945, rowP 368474 13280334, rowP 1089188 10830723, rowP 2173296 8518856, rowP 3595685 6398283, rowP 5323409 4518125, rowP 7316446 2921935, rowP 9528629 1646684, rowP 11908718 721914, rowP 14401579 169045, rowP 16949469 884, rowP 19493368 221326, rowP 21974352 825264, rowP 24334950 1798710, rowP 26520483 3119114, rowP 28480324 4755892, rowP 30169078 6671129, rowP 31547626 8820460, rowP 32584035 11154100, rowP 33254299 13617993, rowP 33542892 16155065, rowP 33443128 18706549, rowP 32957319 21213341, rowP 32096718 23617377, rowP 30881260 25862968, rowP 29339099 27898100, rowP 27505957 29675629, rowP 25424297 31154383, rowP 23142338 32300108, rowP 20712939 33086264, rowP 18192374 33494641, rowP 15639029 33515779, rowP 13112048 33149189, rowP 10669966 32403363, rowP 8369351 31295576, rowP 6263494 29851489, rowP 4401174 28104553, rowP 2825530 26095233, rowP 1573060 23870073, rowP 672775 21480615, rowP 145530 18982209, rowP 3537 16432727, rowP 250085 13891225, rowP 879464 11416573]⟩
def rowsW_row14 : TRow := ⟨3, [rowP 33339723 19452719, rowP 32701093 22059743, rowP 31654888 24531559, rowP 30227885 26804901, rowP 28456608 28821582, rowP 26386395 30529984, rowP 24070233 31886381, rowP 21567404 32856055, rowP 18941969 33414187, rowP 16261126 33546492, rowP 13593493 33249583, rowP 11007348 32531060, rowP 8568885 31409313, rowP 6340515 29913054, rowP 4379276 28080581, rowP 2735364 25958794, rowP 1450858 23602004, rowP 558633 21070530, rowP 81527 18429169, rowP 31751 15745525, rowP 410579 13088288, rowP 1208315 10525470, rowP 2404541 8122666, rowP 3968640 5941378, rowP 5860577 4037436, rowP 8031928 2459572, rowP 10427116 1248171, rowP 12984837 434240, rowP 15639625 38611, rowP 18323530 71411, rowP 20967857 531801, rowP 23504923 1407995, rowP 25869791 2677569, rowP 28001933 4308026, rowP 29846776 6257635, rowP 31357100 8476496, rowP 32494248 10907815, rowP 33229115 13489364, rowP 33542892 16155065, rowP 33427547 18836691, rowP 32886033 21465604, rowP 31932209 23974516, rowP 30590490 26299212, rowP 28895217 28380190, rowP 26889781 30164187, rowP 24625510 31605541, rowP 22160361 32667361, rowP 19557429 33322468, rowP 16883337 33554096, rowP 14206529 33356315, rowP 11595518 32734188, rowP 9117133 31703639, rowP 6834811 30291044, rowP 4806966 28532559, rowP 3085503 26473194, rowP 1714483 24165657, rowP 728997 21669012, rowP 154270 19047160, rowP 5010 16367208, rowP 285039 13697750, rowP 987190 11107112, rowP 2093490 8661602, rowP 3575624 6423813, rowP 5395655 4451021]⟩
def rowsW_row15 : TRow := ⟨3, [rowP 33318315 19582031, rowP 32616613 22307899, rowP 31469076 24878093, rowP 29908003 27220270, rowP 27977335 29268504, rowP 25731415 30965143, rowP 23233459 32262431, rowP 20553778 33123853, rowP 17767796 33525162, rowP 14953933 33455064, rowP 12191390 32915530, rowP 9557925 31921747, rowP 7127664 30501687, rowP 4969010 28695322, rowP 3142725 26553495, rowP 1700213 24136493, rowP 682076 21512347, rowP 116974 18754921, rowP 20811 15941828, rowP 396294 13152248, rowP 1232855 10464702, rowP 2506947 7954835, rowP 4182707 5693294, rowP 6212967 3743734, rowP 8540582 2161031, rowP 11100036 989733, rowP 13819286 262809, rowP 16621794 719, rowP 19428676 210842, rowP 22160928 887262, rowP 24741642 2010940, rowP 27098180 3550248, rowP 29164212 5461859, rowP 30881584 7691965, rowP 32201957 10177796, rowP 33088166 12849383, rowP 33515267 15631527, rowP 33471239 18445919, rowP 32957319 21213341, rowP 31987975 23855899, rowP 30590490 26299212, rowP 28804200 28474507, rowP 26679383 30320555, rowP 24275848 31785396, rowP 21661247 32827798, rowP 18909174 33418421, rowP 16097092 33540640, rowP 13304154 33191015, rowP 10608973 32379387, rowP 8087411 31128601, rowP 5810443 29473864, rowP 3842159 27461750, rowP 2237961 25148897, rowP 1043003 22600404, rowP 290919 19888005, rowP 2879 17088045, rowP 186990 14279337, rowP 838070 11540936, rowP 1937793 8949923, rowP 3455204 6579226, rowP 5347593 4495574, rowP 7561694 2757617, rowP 10035187 1414272, rowP 12698449 503352]⟩
def rowsW_row16 : TRow := ⟨3, [rowP 33295898 19711171, rowP 32528266 22554704, rowP 31275194 25220177, rowP 29575300 27625442, rowP 27480975 29696369, rowP 25056764 31369133, rowP 22377381 32592181, rowP 19525404 33327818, rowP 16588729 33553373, rowP 13657862 33261894, rowP 10823133 32462364, rowP 8171906 31179425, rowP 5785891 29452616, rowP 3738624 27335156, rowP 2093201 24892306, rowP 900332 22199352, rowP 196783 19339290, rowP 4235 16400266, rowP 328623 13472859, rowP 1159949 10647291, rowP 2472593 8010645, rowP 4226099 5644181, rowP 6366425 3620832, rowP 8827608 2002957, rowP 11533793 840418, rowP 14401579 169045, rowP 17342581 9528, rowP 20266158 366784, rowP 23082208 1229803, rowP 25703940 2571986, rowP 28050555 4351968, rowP 30049731 6514890, rowP 31639853 8994093, rowP 32771915 11713169, rowP 33411027 14588316, rowP 33537493 17530925, rowP 33147414 20450304, rowP 32252813 23256480, rowP 30881260 25862968, rowP 29075027 28189438, rowP 26889781 30164187, rowP 24392869 31726356, rowP 21661247 32827798, rowP 18779101 33434569, rowP 15835257 33527967, rowP 12920445 33105115, rowP 10124496 32179043, rowP 7533582 30778294, rowP 5227552 28946038, rowP 3277477 26738744, rowP 1743459 24224440, rowP 672775 21480615, rowP 98423 18591834, rowP 38103 15647127, rowP 493676 12737249, rowP 1451101 9951881, rowP 2880870 7376867, rowP 4738918 5091568, rowP 6967981 3166415, rowP 9499361 1660741, rowP 12255041 620950, rowP 15150092 79088, rowP 18095291 51856, rowP 20999867 540092]⟩
def rowsW_row17 : TRow := ⟨3, [rowP 33272473 19840133, rowP 32436074 22800099, rowP 31073348 25557624, rowP 29230099 28020020, rowP 26968283 30104523, rowP 24363924 31741066, rowP 21504559 32874644, rowP 18486299 33467153, rowP 15410593 33498678, rowP 12380821 32968160, rowP 9498822 31893431, rowP 6861465 30310614, rowP 4557397 28272911, rowP 2664062 25848813, rowP 1245101 23119801, rowP 348206 20177600, rowP 3524 17121106, rowP 222642 14053053, rowP 998193 11076564, rowP 2304110 8291687, rowP 4096499 5792025, rowP 6315113 3661599, rowP 8885380 1972017, rowP 11720908 780068, rowP 14726390 125816, rowP 17800804 31253, rowP 20840813 499557, rowP 23744236 1514987, rowP 26413482 3043413, rowP 28758834 5033460, rowP 30701459 7418240, rowP 32176060 10117594, rowP 33133074 13040792, rowP 33540334 16089579, rowP 33384150 19161479, rowP 32669772 22153239, rowP 31421212 24964300, rowP 29680437 27500175, rowP 27505957 29675629, rowP 24970862 31417541, rowP 22160361 32667361, rowP 19168922 33383079, rowP 16097092 33540640, rowP 13048123 33134747, rowP 10124496 32179043, rowP 7424481 30705652, rowP 5038831 28764096, rowP 3047733 26419637, rowP 1518111 23751075, rowP 501380 20848108, rowP 31714 17808309, rowP 124899 14733853, rowP 777803 11728079, rowP 1968481 8892016, rowP 3656912 6320992, rowP 5786343 4101424, rowP 8285201 2307915, rowP 11069493 1000750, rowP 14045633 223864, rowP 17113588 3372, rowP 20170237 346683, rowP 23112839 1242260, rowP 25842487 2659998, rowP 28267433 4552246]⟩
def rowsW_row18 : TRow := ⟨3, [rowP 33248041 19968907, rowP 32340059 23044024, rowP 30863650 25890247, rowP 28872739 28403620, rowP 26440043 30492343, rowP 23654417 32080126, rowP 20617603 33108976, rowP 17440520 33541314, rowP 14239210 33361350, rowP 11130600 32575656, rowP 8228231 31212929, rowP 5638110 29322944, rowP 3454841 26974730, rowP 1758166 24254056, rowP 610058 21260293, rowP 52448 18102787, rowP 105705 14896865, rowP 767883 11759622, rowP 2014795 8805645, rowP 3800900 6142827, rowP 6060960 3868426, rowP 8712427 2065514, rowP 11658458 799941, rowP 14791450 117932, rowP 17996971 44398, rowP 21157940 582024, rowP 24158906 1711173, rowP 26890258 3390604, rowP 29252234 5558977, rowP 31158565 8137091, rowP 32539623 11030782, rowP 33344964 14134361, rowP 33545174 17334468, rowP 33132941 20514222, rowP 32123321 23557483, rowP 30553190 26353097, rowP 28479896 28798956, rowP 25979166 30805725, rowP 23142338 32300108, rowP 20073027 33227523, rowP 16883337 33554096, rowP 13689771 33267900, rowP 10608973 32379387, rowP 7753468 30921011, rowP 5227552 28946038, rowP 3123483 26526603, rowP 1518111 23751075, rowP 470073 20720830, rowP 17648 17546545, rowP 177359 14344161, rowP 943375 11230644, rowP 2287715 8319712, rowP 4161280 5717689, rowP 6495636 3519610, rowP 9205524 1805760, rowP 12191965 638738, rowP 15345881 61168, rowP 18552075 94145, rowP 21693444 736465, rowP 24655249 1964668, rowP 27329312 3733894, rowP 29617963 5979522, rowP 31437610 8619532, rowP 32721792 11557499]⟩
def rowsW_row19 : TRow := ⟨3, [rowP 33222603 20097487, rowP 32240244 23286418, rowP 30646214 26217865, rowP 28503567 28775867, rowP 25897061 30859239, rowP 22929801 32385568, rowP 19719163 33294477, rowP 16392151 33550012, rowP 13080370 33142065, rowP 9914825 32086774, rowP 7020737 30425882, rowP 4512585 28225089, rowP 2489586 25571453, rowP 1031763 22569943, rowP 196783 19339290, rowP 17675 16007289, rowP 501525 12705743, rowP 1629193 9565253, rowP 3356072 6710047, rowP 5613851 4253068, rowP 8313219 2291507, rowP 11347398 902958, rowP 14596365 142347, rowP 17931599 39761, rowP 21221169 599260, rowP 24334950 1798710, rowP 27149769 3590665, rowP 29554281 5904241, rowP 31453371 8647920, rowP 32771915 11713169, rowP 33457757 14978737, rowP 33483766 18315447, rowP 32848913 21591309, rowP 31578313 24676741, rowP 29722225 27449690, rowP 27354071 29800468, rowP 24567528 31636085, rowP 21472823 32883930, rowP 18192374 33494641, rowP 14855946 33444060, rowP 11595518 32734188, rowP 8540062 31393107, rowP 5810443 29473864, rowP 3514637 27052379, rowP 1743459 24224440, rowP 566972 21101910, rowP 31714 17808309, rowP 158858 14473920, rowP 943375 11230644, rowP 2354231 8206772, rowP 4335618 5521923, rowP 6809157 3282299, rowP 9677003 1576493, rowP 12825712 471983, rowP 16130731 12460, rowP 19461323 216100, rowP 22685739 1074849, rowP 25676432 2554736, rowP 28315099 4597223, rowP 30497361 7121513, rowP 32136895 10027755, rowP 33168846 13200985, rowP 33552393 16515680, rowP 33272364 19840721]⟩
def rowsW_row20 : TRow := ⟨4, [rowP 33196162 20225864, rowP 32136655 23527224, rowP 30421160 26540297, rowP 28122945 29136398, rowP 25340165 31204650, rowP 22191669 32656720, rowP 18811928 33430591, rowP 15345285 33493212, rowP 11939799 32841909, rowP 8740914 31504498, rowP 5885252 29538098, rowP 3494776 27026693, rowP 1671581 24077542, rowP 493532 20816601, rowP 10945 17383142, rowP 244429 13923805, rowP 1184013 10586333, rowP 2789568 7513269, rowP 4992523 4835859, rowP 7698790 2668453, rowP 10792789 1103619, rowP 14142377 208190, rowP 17604496 20408, rowP 21031283 548294, rowP 24276383 1769302, rowP 27201200 3631284, rowP 29680819 6054716, rowP 31609337 8936096, rowP 32904389 12152363, rowP 33510664 15566153, rowP 33402270 19031666, rowP 32583835 22400894, rowP 31090314 25529940, rowP 28985494 28285165, rowP 26359271 30548896, rowP 23323806 32224452, rowP 20008743 33240271, rowP 16555664 33552969, rowP 13112048 33149189, rowP 9824967 32046178, rowP 6834811 30291044, rowP 4269285 27958747, rowP 2237961 25148897, rowP 827595 21981501, rowP 98423 18591834, rowP 81586 15124667, rowP 777803 11728079, rowP 2157341 8547134, rowP 4161280 5717689, rowP 6704033 3360585, rowP 9677003 1576493, rowP 12953216 441610, rowP 16392748 4405, rowP 19848701 283551, rowP 23173474 1267127, rowP 26225068 2913123, rowP 28873153 5151242, rowP 31004633 7885895, rowP 32528472 11000288, rowP 33379590 14361408, rowP 33521637 17825706, rowP 32948545 21245223, rowP 31684790 24473916, rowP 29784347 27373889]⟩
def rowsW_row21 : TRow := ⟨5, [rowP 33168719 20354030, rowP 32029315 23766381, rowP 30188611 26857366, rowP 27731244 29484860, rowP 24770205 31528049, rowP 21441643 32892987, rowP 17898608 33516912, rowP 14304011 33371137, rowP 10823133 32462364, rowP 7616028 30832379, rowP 4830159 28556129, rowP 2593622 25738279, rowP 1009255 22508393, rowP 149908 19014985, rowP 55093 15418683, rowP 729172 11884847, rowP 2141148 8575965, rowP 4226099 5644181, rowP 6888158 3224300, rowP 10004921 1427590, rowP 13433078 336664, rowP 17015000 1685, rowP 20585989 438053, rowP 23981848 1625706, rowP 27046434 3510033, rowP 29638836 6004393, rowP 31639853 8994093, rowP 32957478 12341666, rowP 33531125 15893188, rowP 33334418 19485358, rowP 32376401 22953006, rowP 30701125 26136688, rowP 28385620 28890015, rowP 25536354 31086390, rowP 22284338 32624820, rowP 18779101 33434569, rowP 15181816 33478403, rowP 11657889 32754308, rowP 8369351 31295576, rowP 5467412 29169282, rowP 3085503 26473194, rowP 1333148 23331279, rowP 290919 19888005, rowP 6740 16301695, rowP 493676 12737249, rowP 1729339 9358564, rowP 3656912 6320992, rowP 6187763 3764204, rowP 9205524 1805760, rowP 12571435 535713, rowP 16130731 12460, rowP 19719752 260059, rowP 23173474 1267127, rowP 26333092 2987357, rowP 29053325 5341652, rowP 31209096 8221762, rowP 32701281 11495255, rowP 33461269 15011617, rowP 33454114 18609161, rowP 32680146 22122472, rowP 31174953 25390005, rowP 29007743 28261517, rowP 26278167 30604974, rowP 23111731 32312623]⟩
def rowsW_row22 : TRow := ⟨5, [rowP 33140275 20481978, rowP 31918252 24003832, rowP 29948696 27168898, rowP 27328847 29820913, rowP 24188049 31828944, rowP 20681369 33093850, rowP 16981936 33553182, rowP 13272395 33184263, rowP 9735892 32005306, rowP 6547028 30074518, rowP 3863243 27487224, rowP 1817037 24371163, rowP 509435 20880179, rowP 4996 17186625, rowP 328623 13472859, rowP 1464339 9922233, rowP 3356072 6710047, rowP 5910425 3994891, rowP 9001285 1910814, rowP 12476054 560712, rowP 16163177 11240, rowP 19880616 289527, rowP 23444835 1381832, rowP 26679866 3234229, rowP 29425989 5755260, rowP 31547626 8820460, rowP 32940028 12278496, rowP 33534450 15958640, rowP 33301545 19679197, rowP 32252813 23256480, rowP 30440029 26513873, rowP 27952694 29290555, rowP 24913611 31449436, rowP 21472823 32883930, rowP 17800207 33523214, rowP 14077084 33335726, rowP 10487271 32330722, rowP 7208000 30557821, rowP 4401174 28104553, rowP 2205370 25092040, rowP 728997 21669012, rowP 44947 18004470, rowP 186990 14279337, rowP 1148115 10677527, rowP 2880870 7376867, rowP 5299705 4540315, rowP 8285201 2307915, rowP 11689958 789883, rowP 15345881 61168, rowP 19072470 157745, rowP 22685739 1074849, rowP 26007297 2767199, rowP 28873153 5151242, rowP 31141817 8109275, rowP 32701281 11495255, rowP 33474553 15142013, rowP 33423456 18869504, rowP 32550511 22493695, rowP 30898817 25835656, rowP 28549922 28730389, rowP 25619792 31034979, rowP 22253092 32635644, rowP 18616041 33453357, rowP 14888205 33447747]⟩
def rowsW_row23 : TRow := ⟨7, [rowP 33110832 20609700, rowP 31803492 24239519, rowP 29701546 27474723, rowP 26916146 30144230, rowP 23594587 32106874, rowP 19912519 33258867, rowP 16064651 33539293, rowP 12254465 32933320, rowP 8683447 31472994, rowP 5540437 29235538, rowP 2991641 26339271, rowP 1171842 22937352, rowP 177273 19209678, rowP 60528 15353373, rowP 827781 11572362, rowP 2438458 8066589, rowP 4807385 5021445, rowP 7809291 2597959, rowP 11285431 924289, rowP 15051983 88940, rowP 18909767 136086, rowP 22654779 1063234, rowP 26088979 2821355, rowP 29030763 5317479, rowP 31324564 8419607, rowP 32849085 11963694, rowP 33523707 15762326, rowP 33312755 19614627, rowP 32227385 23316882, rowP 30324992 26673312, rowP 27706177 29506425, rowP 24509426 31666403, rowP 20903787 33039023, rowP 17079929 33551700, rowP 13240064 33177323, rowP 9587248 31935690, rowP 6314645 29892459, rowP 3595316 27155678, rowP 1573060 23870073, rowP 354817 20209389, rowP 5010 16367208, rowP 542137 12546708, rowP 1937793 8949923, rowP 4118175 5767054, rowP 6967981 3166415, rowP 10336511 1285530, rowP 14045633 223864, rowP 17899205 37558, rowP 21693444 736465, rowP 25227707 2283625, rowP 28315099 4597223, rowP 30792354 7554912, rowP 32528472 11000288, rowP 33431646 14751155, rowP 33454114 18609161, rowP 32594689 22370293, rowP 30898817 25835656, rowP 28456179 28821998, rowP 25395944 31171398, rowP 21879940 32759618, rowP 18094099 33502669, rowP 14238619 33361259, rowP 10517383 32342866, rowP 7127174 30501343]⟩
def rowsW_row24 : TRow := ⟨8, [rowP 33080393 20737189, rowP 31685065 24473384, rowP 29447296 27774671, rowP 26493544 30454493, rowP 22990724 32361415, rowP 19136780 33387677, rowP 15149497 33475285, rowP 11254196 32619287, rowP 7671000 30868057, rowP 4602395 28320557, rowP 2221786 25120744, rowP 663703 21449440, rowP 16190 17514109, rowP 315841 13537137, rowP 1545720 9743260, rowP 3636329 6346872, rowP 6469526 3539900, rowP 9885210 1480967, rowP 13690359 286421, rowP 17669946 23768, rowP 21599085 707849, rowP 25255741 2300006, rowP 28433277 4710269, rowP 30952131 7802432, rowP 32669963 11401758, rowP 33489699 15304851, rowP 33365016 19291147, rowP 32302959 23135381, rowP 30363545 26620316, rowP 27656370 29549019, rowP 24334416 31755990, rowP 20585406 33116514, rowP 16621196 33553706, rowP 12665803 33042862, rowP 8942744 31612850, rowP 5662410 29344478, rowP 3010172 26365933, rowP 1135907 22845531, rowP 145530 18982209, rowP 95005 14994284, rowP 987190 11107112, rowP 2771666 7540357, rowP 5347593 4495574, rowP 8569406 2144825, rowP 12255041 620950, rowP 16196223 10062, rowP 20170237 346683, rowP 23952511 1611791, rowP 27329312 3733894, rowP 30109815 6593072, rowP 32136895 10027755, rowP 33296003 13843848, rowP 33521637 17825706, rowP 32801047 21748313, rowP 31174953 25390005, rowP 28735245 28544989, rowP 25619792 31034979, rowP 22004646 32719265, rowP 18094099 33502669, rowP 14109135 33340921, rowP 10274944 32243160, rowP 6808195 30271422, rowP 3904794 27537129, rowP 1728810 24194795]⟩
def rowsW_row25 : TRow := ⟨10, [rowP 33048958 20864435, rowP 31562997 24705371, rowP 29186087 28068578, rowP 26061455 30751401, rowP 22377381 32592181, rowP 18355858 33479996, rowP 14239210 33361350, rowP 10275495 32243392, rowP 6703555 30193487, rowP 3738624 27335156, rowP 1559361 23840635, rowP 297082 19920492, rowP 27848 15810945, rowP 767883 11759622, rowP 2472593 8010645, rowP 5039259 4789916, rowP 8313219 2291507, rowP 12097196 665965, rowP 16163177 11240, rowP 20266158 366784, rowP 24158906 1711173, rowP 27606854 3963399, rowP 30402240 6987747, rowP 32376621 10601981, rowP 33411027 14588316, rowP 33443128 18706549, rowP 32470990 22708525, rowP 30553190 26353097, rowP 27805289 29420655, rowP 24392869 31726356, rowP 20521552 33131265, rowP 16424612 33550726, rowP 12348918 32959464, rowP 8540062 31393107, rowP 5227552 28946038, rowP 2610991 25765711, rowP 848046 22043764, rowP 44947 18004470, rowP 250085 13891225, rowP 1451101 9951881, rowP 3575624 6423813, rowP 6495636 3519610, rowP 10035187 1414272, rowP 13980993 234661, rowP 18095291 51856, rowP 22130166 876873, rowP 25842487 2659998, rowP 29008562 5293786, rowP 31437610 8619532, rowP 32983267 12436837, rowP 33552393 16515680, rowP 33110696 20610283, rowP 31684790 24473916, rowP 29360598 27873768, rowP 26278167 30604974, rowP 22623236 32502959, rowP 18616041 33453357, rowP 14498044 33398899, rowP 10517383 32342866, rowP 6913922 30348892, rowP 3904794 27537129, rowP 1671320 24077004, rowP 348085 20177015, rowP 14821 16072164]⟩
def rowsW_row26 : TRow := ⟨14, [rowP 33016531 20991432, rowP 31437320 24935421, rowP 28918062 28356284, rowP 25620300 31034664, rowP 21755494 32798817, rowP 17571468 33535621, rowP 13336512 33197829, rowP 9322183 31807101, rowP 5785891 29452616, rowP 2954394 26285348, rowP 1009255 22508393, rowP 75201 18363939, rowP 212127 14117740, rowP 1411252 10042073, rowP 3595685 6398283, rowP 6625355 3420019, rowP 10305991 1298255, rowP 14401579 169045, rowP 18649500 104797, rowP 22777364 1109631, rowP 26520483 3119114, rowP 29638836 6004393, rowP 31932466 9580455, rowP 33254299 13617993, rowP 33519576 17858109, rowP 32711287 22028916, rowP 30881260 25862968, rowP 28146843 29114417, rowP 24683374 31574771, rowP 20712939 33086264, rowP 16490136 33551975, rowP 12285741 32942042, rowP 8369351 31295576, rowP 4992097 28718152, rowP 2370538 25375042, rowP 672775 21480615, rowP 7673 17284594, rowP 417881 13056038, rowP 1877095 9066094, rowP 4291747 5570608, rowP 7507001 2793722, rowP 11316687 913496, rowP 15476517 50496, rowP 19719752 260059, rowP 23774303 1528749, rowP 27380181 3775212, rowP 30306168 6855400, rowP 32364641 10571803, rowP 33423605 14686114, rowP 33415156 18934512, rowP 32339836 23044578, rowP 30266597 26752764, rowP 27328382 29821289, rowP 23713597 32053393, rowP 19654031 33305945, rowP 15409997 33498630, rowP 11253632 32619090, rowP 7451455 30723726, rowP 4247271 27934073, rowP 1846542 24429011, rowP 403210 20433295, rowP 9824 16203140, rowP 691610 12009797, rowP 2404850 8122154]⟩
def rowsW_row27 : TRow := ⟨18, [rowP 32983112 21118172, rowP 31308063 25163480, rowP 28643368 28637628, rowP 25170510 31304004, rowP 21126012 32981010, rowP 16785333 33554430, rowP 12444101 32985210, rowP 8397982 31312119, rowP 4922545 28649105, rowP 2254489 25177537, rowP 575527 21133851, rowP 7 16793450, rowP 567126 12451943, rowP 2238259 8405016, rowP 4899592 4928290, rowP 8369868 2258555, rowP 12412741 577637, rowP 16752864 17, rowP 21094645 565035, rowP 25142380 2234210, rowP 28620392 4893860, rowP 31291806 8362845, rowP 32974680 12404904, rowP 33554400 16744746, rowP 32991483 21086800, rowP 31324266 25135343, rowP 28666300 28614642, rowP 25198608 31287733, rowP 21157363 32972563, rowP 16817802 33554382, rowP 12475476 32993566, rowP 8426127 31328308, rowP 4945543 28672025, rowP 2270774 25205627, rowP 583989 21165198, rowP 70 16825919, rowP 558786 12483323, rowP 2222084 8433169, rowP 4876682 4951299, rowP 8341786 2274853, rowP 12381398 586114, rowP 16720395 96, rowP 21063261 556710, rowP 25114219 2218048, rowP 28597372 4870962, rowP 31275495 8334771, rowP 32966188 12373565, rowP 33554306 16712278, rowP 32999793 21055413, rowP 31340415 25107174, rowP 28689186 28591610, rowP 25226674 31271408, rowP 21188698 32964056, rowP 16850271 33554272, rowP 12506868 33001861, rowP 8454304 31344443, rowP 4968585 28694901, rowP 2287112 25233686, rowP 592511 21196529, rowP 196 16858388, rowP 550506 12514718, rowP 2205963 8461353, rowP 4853818 4974353, rowP 8313735 2291206]⟩
def rowsW_row28 : TRow := ⟨23, [rowP 32948704 21244647, rowP 31175260 25389492, rowP 28362156 28912459, rowP 24712523 31559159, rowP 20489895 33138480, rowP 15999180 33536381, rowP 11564646 32724130, rowP 7506502 30760379, rowP 4117782 27786926, rowP 1643179 24018480, rowP 261380 19727154, rowP 72162 15222818, rowP 1089188 10830723, rowP 3239021 6868014, rowP 6366425 3620832, rowP 10245575 1323651, rowP 14596365 142347, rowP 19104629 162219, rowP 23444835 1381832, rowP 27303583 3713121, rowP 30402240 6987747, rowP 32517056 10969255, rowP 33495323 15370145, rowP 33266404 19872638, rowP 31846827 24151616, rowP 29339099 27898100, rowP 25924297 30841563, rowP 21849000 32769463, rowP 17407477 33542589, rowP 12920445 33105115, rowP 8711903 31488630, rowP 5085745 28809858, rowP 2303808 25262229, rowP 566972 21101910, rowP 651 16629313, rowP 645739 12167395, rowP 2455654 8038345, rowP 5299705 4540315, rowP 8972529 1925891, rowP 13208916 383857, rowP 17702964 25560, rowP 22130166 876873, rowP 26170839 2876323, rowP 29533215 5879534, rowP 31974501 9669649, rowP 33318415 13972989, rowP 33467917 18478818, rowP 32412211 22861778, rowP 30227527 26805380, rowP 27071619 30024866, rowP 23172368 32287760, rowP 18811334 33430664, rowP 14303420 33371049, rowP 9974134 32113221, rowP 6136088 29748005, rowP 3066420 26446190, rowP 986786 22446193, rowP 47353 18036850, rowP 315956 13536550, rowP 1773200 9270253, rowP 4313858 5546022, rowP 7754476 2632777, rowP 11846611 740878, rowP 16294776 6937]⟩
def rowsW_row29 : TRow := ⟨30, [rowP 32913309 21370849, rowP 31038941 25613401, rowP 28074581 29180623, rowP 24246788 31799880, rowP 19848113 33270989, rowP 15214736 33481515, rowP 10700776 32415370, rowP 6651225 30154034, rowP 3375580 26870339, rowP 1124192 22815249, rowP 69130 18298685, rowP 291030 13665839, rowP 1772932 9270788, rowP 4401578 5449437, rowP 7976066 2493842, rowP 12223207 629894, rowP 16818400 50, rowP 21410445 652447, rowP 25648383 2537224, rowP 29208318 5510332, rowP 31818171 9344542, rowP 33278478 13746815, rowP 33477630 18380695, rowP 32400406 22892025, rowP 30129137 26936013, rowP 26837411 30203587, rowP 22776806 32445013, rowP 18257666 33488985, rowP 13625378 33255714, rowP 9233979 31763027, rowP 5419092 29125009, rowP 2472281 25543276, rowP 618764 21291573, rowP 202 16694847, rowP 663869 12104417, rowP 2559044 7871119, rowP 5540881 4318493, rowP 9381487 1718060, rowP 13787331 268564, rowP 18421686 80788, rowP 22930358 1169082, rowP 26968758 3450272, rowP 30228242 6750009, rowP 32459694 10816104, rowP 33492569 15337793, rowP 33247927 19969494, rowP 31744465 24357216, rowP 29097090 28165616, rowP 25508134 31103626, rowP 21251894 32946700, rowP 16653664 33553977, rowP 12064877 32879043, rowP 7836243 30973482, rowP 4290948 27982933, rowP 1699950 24135955, rowP 261274 19726566, rowP 84875 15091764, rowP 1184234 10585778, rowP 3475330 6552989, rowP 6783059 3301615, rowP 10854619 1080151, rowP 15378830 58379, rowP 20009916 314390, rowP 24393935 1828618]⟩
def rowsW_row30 : TRow := ⟨39, [rowP 32876929 21496770, rowP 30899140 25835152, rowP 27780800 29441974, rowP 23773760 32025932, rowP 19201646 33378333, rowP 14433725 33389952, rowP 9855075 32059851, rowP 5835488 29495454, rowP 2699606 25903874, rowP 700696 21575183, rowP 199 16858986, rowP 654691 12136185, rowP 2611311 7788215, rowP 5712035 4166238, rowP 9706434 1562781, rowP 14271901 188111, rowP 19039709 153254, rowP 23624788 1461024, rowP 27656825 4005800, rowP 30810176 7582053, rowP 32830160 11900950, rowP 33553634 16613677, rowP 32922169 21339612, rowP 30986763 25697067, rowP 27903729 29334113, rowP 23922066 31957007, rowP 19363353 33353912, rowP 14595772 33412007, rowP 10004374 32126600, rowP 5959981 29601506, rowP 2789238 26040664, rowP 748228 21731663, rowP 1793 17022518, rowP 610217 12293562, rowP 2524363 7926726, rowP 5589634 4274696, rowP 9558465 1632427, rowP 14110316 213320, rowP 18877557 131990, rowP 23475166 1395004, rowP 27531817 3900356, rowP 30719878 7445702, rowP 32781865 11744704, rowP 33551243 16450154, rowP 32965874 21182020, rowP 31073035 25558133, rowP 28025600 29225059, rowP 24069694 31886641, rowP 19524814 33327916, rowP 14758026 33432480, rowP 10154316 32191890, rowP 6085502 29706339, rowP 2880200 26176573, rowP 797284 21887673, rowP 4981 17186028, rowP 567280 12451365, rowP 2438768 8066078, rowP 5468295 4384343, rowP 9411182 1703512, rowP 13948983 240103, rowP 18715206 112307, rowP 23324907 1330445, rowP 27405787 3796135, rowP 30628255 7310237]⟩
def rowsW_row31 : TRow := ⟨51, [rowP 32839567 21622404, rowP 30755892 26054693, rowP 27480975 29696369, rowP 23293899 32237093, rowP 18551481 33460349, rowP 13657862 33261894, rowP 9030071 31658638, rowP 5062480 28787209, rowP 2093201 24892306, rowP 375272 20305847, rowP 55093 15418683, rowP 1159949 10647291, rowP 3595685 6398283, rowP 7154732 3033752, rowP 11533793 840418, rowP 16359691 5196, rowP 21221169 599260, rowP 25703940 2571986, rowP 29425989 5755260, rowP 32070128 9877810, rowP 33411027 14588316, rowP 33334418 19485358, rowP 31846827 24151616, rowP 29075027 28189438, rowP 25255225 31254727, rowP 20712939 33086264, rowP 15835257 33527967, rowP 11037848 32542197, rowP 6729538 30212957, rowP 3277477 26738744, rowP 975844 22415623, rowP 20781 17612006, rowP 493676 12737249, rowP 2354231 8206772, rowP 5443891 4406656, rowP 9499361 1660741, rowP 14175038 203029, rowP 19072470 157745, rowP 23774303 1528749, rowP 27879855 4199204, rowP 31039256 7941539, rowP 32983267 12436837, rowP 33546221 17302016, rowP 32680146 22122472, rowP 30458847 26487413, rowP 27071619 30024866, rowP 22807117 32433373, rowP 18028755 33507685, rowP 13143739 33156252, rowP 8568363 31409021, rowP 4692533 28414888, rowP 1846542 24429011, rowP 272921 19791059, rowP 105772 14896271, rowP 1359339 10161775, rowP 3926794 5991037, rowP 7589344 2739481, rowP 12034871 684200, rowP 16884533 343, rowP 21725050 746186, rowP 26143919 2858170, rowP 29764572 6156314, rowP 32278462 10359556, rowP 33471357 15109702]⟩
def rowsW_row32 : TRow := ⟨67, [rowP 32801224 21747742, rowP 30609231 26271968, rowP 27175270 29943667, rowP 22807675 32433158, rowP 17898608 33516912, rowP 12888853 33097620, rowP 8228231 31212929, rowP 4335216 28032065, rowP 1559361 23840635, rowP 149908 19014985, rowP 233409 13988407, rowP 1802368 9212235, rowP 4715909 5115317, rowP 8712427 2065514, rowP 13433078 336664, rowP 18453996 84002, rowP 23324357 1330212, rowP 27606854 3963399, rowP 30916965 7747130, rowP 32957478 12341666, rowP 33545174 17334468, rowP 32627287 22277234, rowP 30286232 26726158, rowP 26732211 30281772, rowP 22284338 32624820, rowP 17341983 33544923, rowP 12348918 32959464, rowP 7753468 30921011, rowP 3968254 27612596, rowP 1333148 23331279, rowP 84755 18461477, rowP 335167 13440446, rowP 2061901 8719022, rowP 5109913 4721137, rowP 9205524 1805760, rowP 13980993 234661, rowP 19007533 148906, rowP 23833814 1556197, rowP 28026487 4330173, rowP 31209096 8221762, rowP 33095876 12881538, rowP 33517413 17891105, rowP 32435859 22800657, rowP 29948326 27169368, rowP 26278167 30604974, rowP 21754923 32798994, rowP 16784735 33554430, rowP 11813871 32803450, rowP 7288663 30613485, rowP 3615426 27181170, rowP 1123977 22814691, rowP 38023 17906111, rowP 455070 12896168, rowP 2337672 8234701, rowP 5516791 4340262, rowP 9706976 1562529, rowP 14531994 150912, rowP 19558609 232161, rowP 24335484 1798979, rowP 28433707 4710684, rowP 31485301 8705835, rowP 33216266 13425709, rowP 33471179 18446514, rowP 32227152 23317433]⟩
def rowsW_row33 : TRow := ⟨87, [rowP 32761903 21872777, rowP 30459193 26486926, rowP 26863854 30183733, rowP 22315562 32613935, rowP 17244025 33547936, rowP 12128385 32897493, rowP 7451952 30724058, rowP 3656539 27232971, rowP 1100726 22754058, rowP 25976 17710472, rowP 533830 12578715, rowP 2576306 7843619, rowP 5960438 3952540, rowP 10366505 1273095, rowP 15378234 58429, rowP 20522135 423300, rowP 25312228 2333236, rowP 29295960 5607793, rowP 32096962 9937600, rowP 33450604 14913592, rowP 33228998 20065654, rowP 31453081 24907034, rowP 28290635 28980336, rowP 24040439 31900726, rowP 19104037 33392295, rowP 13947805 33314126, rowP 9058886 31673603, rowP 4899169 28625717, rowP 1861653 24458424, rowP 233310 19565434, rowP 167982 14409023, rowP 1671841 9476351, rowP 4602806 5233441, rowP 8683971 2081149, rowP 13529759 317294, rowP 18682356 108520, rowP 23654962 1474550, rowP 27977781 4286326, rowP 31242406 8278201, rowP 33140407 13073036, rowP 33492466 18217829, rowP 32265323 23226518, rowP 29574913 27625898, rowP 25675419 31000329, rowP 20935250 33031007, rowP 15802244 33526078, rowP 10761351 32438772, rowP 6288816 29871812, rowP 2807192 26067717, rowP 645410 21385886, rowP 7710 16268642, rowP 954337 11199447, rowP 3395860 6657221, rowP 7101609 3071100, rowP 11721478 779888, rowP 16818998 52, rowP 21912569 805268, rowP 26520969 3119462, rowP 30208811 6723996, rowP 32627679 11278326, rowP 33549047 16352174, rowP 32885866 21466178, rowP 30700792 26137184, rowP 27200263 29923890]⟩
def rowsW_row34 : TRow := ⟨113, [rowP 32721606 21997500, rowP 30305815 26699513, rowP 26546897 30416435, rowP 21818041 32779248, rowP 16588729 33553373, rowP 11378130 32661952, rowP 6703555 30193487, rowP 3029098 26393048, rowP 719560 21637945, rowP 4235 16400266, rowP 954139 11200011, rowP 3474965 6553463, rowP 7316446 2921935, rowP 12097196 665965, rowP 17342581 9528, rowP 22531836 1017795, rowP 27149769 3590665, rowP 30737911 7472702, rowP 32940028 12278496, rowP 33537493 17530925, rowP 32470990 22708525, rowP 29846401 27297261, rowP 25924297 30841563, rowP 21094067 32989549, rowP 15835257 33527967, rowP 10669966 32403363, rowP 6111005 29727387, rowP 2610991 25765711, rowP 517406 20911654, rowP 38103 15647127, rowP 1220667 10494797, rowP 3947693 5966187, rowP 7948440 2510902, rowP 12825712 471983, rowP 18095291 51856, rowP 23234011 1292230, rowP 27731697 4069961, rowP 31141817 8109275, rowP 33125813 13009145, rowP 33486711 18283112, rowP 32188683 23407572, rowP 29360598 27873768, rowP 25283227 31238292, rowP 20361376 33167114, rowP 15083688 33468739, rowP 9974134 32113221, rowP 5539993 29235137, rowP 2221489 25120225, rowP 348085 20177015, rowP 105772 14896271, rowP 1518609 9802268, rowP 4446327 5400742, rowP 8598262 2128677, rowP 13562207 310926, rowP 18845340 127956, rowP 23923148 1597933, rowP 28291505 4574916, rowP 31516718 8763349, rowP 33278586 13747403, rowP 33402189 19032258, rowP 31875258 24093232, rowP 28849385 28427867, rowP 24624982 31605821, rowP 19621449 33311583]⟩
def rowsW_row35 : TRow := ⟨146, [rowP 32680337 22121905, rowP 30149134 26909677, rowP 26224574 30641645, rowP 21315597 32928936, rowP 15933721 33533214, rowP 10639736 32391514, rowP 5985278 29622801, rowP 2455342 25515575, rowP 417749 20497810, rowP 84815 15092359, rowP 1491233 9862470, rowP 4490453 5353099, rowP 8769956 2034123, rowP 13883818 251380, rowP 19299172 190633, rowP 24451738 1858211, rowP 28804617 5080353, rowP 31904238 9521310, rowP 33427620 14718334, rowP 33216027 20129893, rowP 31291506 25192103, rowP 27854594 29377480, rowP 23263416 32249907, rowP 17996374 33510076, rowP 12602296 33026678, rowP 7643246 30850082, rowP 3635957 27207091, rowP 997990 22477304, rowP 4221 17153568, rowP 758202 11790615, rowP 3181368 6947267, rowP 7021223 3128201, rowP 11877655 731366, rowP 17244622 6512, rowP 22562885 1029168, rowP 27278281 3692774, rowP 30899463 7719782, rowP 33049104 12690576, rowP 33503211 18087199, rowP 32214466 23347321, rowP 29317156 27922837, rowP 25113182 31336977, rowP 20040598 33233986, rowP 14627969 33416197, rowP 9439292 31864623, rowP 5015229 28740937, rowP 1816766 24370630, rowP 177186 19209087, rowP 267332 13794142, rowP 2077811 8690035, rowP 5419972 4428613, rowP 9945559 1453918, rowP 15183006 75914, rowP 20586571 438189, rowP 25593199 2502994, rowP 29681201 6055176, rowP 32424604 10724596, rowP 33537547 16024701, rowP 32904059 21403218, rowP 30590151 26299704, rowP 26836932 30203945, rowP 22035489 32709119, rowP 16686132 33554184, rowP 11346267 32651086]⟩
def rowsW_row36 : TRow := ⟨189, [rowP 32638097 22245984, rowP 29989188 27117368, rowP 25897061 30859239, rowP 20808722 33062851, rowP 15279999 33487491, rowP 9914825 32086774, rowP 5299269 29013707, rowP 1937514 24603979, rowP 196783 19339290, rowP 267226 13794731, rowP 2141148 8575965, rowP 5613851 4253068, rowP 10305991 1298255, rowP 15705019 34295, rowP 21221169 599260, rowP 26251881 2931433, rowP 30247622 6776060, rowP 32771915 11713169, rowP 33549016 17203453, rowP 32494039 22647176, rowP 29722225 27449690, rowP 25536354 31086390, rowP 20393673 33160018, rowP 14855946 33444060, rowP 9528090 31907488, rowP 4992097 28718152, rowP 1743459 24224440, rowP 137043 18917225, rowP 348327 13376245, rowP 2354231 8206772, rowP 5935639 3973498, rowP 10701333 1138845, rowP 16130731 12460, rowP 21630747 717383, rowP 26600585 3176613, rowP 30497361 7121513, rowP 32895408 12121160, rowP 33532774 17629414, rowP 32339836 23044578, rowP 29446905 27775122, rowP 25169992 31304303, rowP 19976289 33246608, rowP 14433133 33389869, rowP 9146035 31718436, rowP 4692533 28414888, rowP 1559110 23840093, rowP 88046 18493779, rowP 440034 12959955, rowP 2576625 7843113, rowP 6264426 3702192, rowP 11100598 989531, rowP 16556860 1447, rowP 22037192 845875, rowP 26942947 3430573, rowP 30738242 7473200, rowP 33008496 12532157, rowP 33505715 18054826, rowP 32175585 23437935, rowP 29163405 28093455, rowP 24798212 31512839, rowP 19556840 33322567, rowP 14011834 33324954, rowP 8768906 31519737, rowP 4400771 28104112]⟩
def rowsW_row37 : TRow := ⟨242, [rowP 32594888 22369729, rowP 29826017 27322535, rowP 25564539 31069098, rowP 20297911 33180864, rowP 14628562 33416274, rowP 9204991 31748401, rowP 4647579 28368026, rowP 1477634 23661820, rowP 57754 18168108, rowP 550354 12515296, rowP 2899088 7349991, rowP 6835292 3263033, rowP 11908718 721914, rowP 17539034 17305, rowP 23082208 1229803, rowP 27904176 4220714, rowP 31453371 8647920, rowP 33323811 14005007, rowP 33301545 19679197, rowP 31389119 25021440, rowP 27805289 29420655, rowP 22959997 32373632, rowP 17407477 33542589, rowP 11782865 32793814, rowP 6729538 30212957, rowP 2825530 26095233, rowP 517406 20911654, rowP 69185 15255151, rowP 1532136 9772751, rowP 4738918 5091568, rowP 9322718 1747064, rowP 14759213 121807, rowP 20426539 401703, rowP 25676432 2554736, rowP 29908375 6334629, rowP 32638291 11309012, rowP 33553915 16908884, rowP 32550511 22493695, rowP 29742855 27424618, rowP 25452105 31137622, rowP 20169066 33207989, rowP 14498044 33398899, rowP 9087729 31688512, rowP 4556987 28272475, rowP 1424074 23541536, rowP 47353 18036850, rowP 584302 12388078, rowP 2973501 7241365, rowP 6941658 3185424, rowP 12034871 684200, rowP 17670543 23800, rowP 23204031 1279763, rowP 28002378 4308426, rowP 31516718 8763349, rowP 33345058 14134951, rowP 33278262 19808792, rowP 31323968 25135861, rowP 27705723 29506815, rowP 22837405 32421674, rowP 17275883 33547019, rowP 11657319 32754125, rowP 6624403 30133689, rowP 2752832 25985453, rowP 485460 20783919]⟩
def rowsW_row38 : TRow := ⟨310, [rowP 32550714 22493133, rowP 29659660 27525127, rowP 25227191 31271107, rowP 19783661 33282859, rowP 13980403 33319671, rowP 8511791 31377138, rowP 4032156 27687689, rowP 1077498 22692776, rowP 1350 16990052, rowP 932473 11261862, rowP 3759459 6193597, rowP 8144050 2391687, rowP 13561620 311040, rowP 19363944 200611, rowP 24856760 2073612, rowP 29382838 5705935, rowP 32400624 10662963, rowP 33549031 16351576, rowP 32690651 22091118, rowP 29928189 27194838, rowP 25592182 31052065, rowP 20201443 33201272, rowP 14400987 33385301, rowP 8884852 31582133, rowP 4313058 28007521, rowP 1232630 23089175, rowP 12149 17415589, rowP 797648 11665620, rowP 3495141 6527265, rowP 7781867 2615342, rowP 13144907 397920, rowP 18942562 140321, rowP 24481127 1873366, rowP 29097902 5389693, rowP 32240476 10268564, rowP 33532834 15926211, rowP 32820343 21685682, rowP 30188252 26857844, rowP 25951499 30823834, rowP 20617021 33109113, rowP 14823100 33440241, rowP 9262995 31777598, rowP 4601984 28320123, rowP 1397768 23481511, rowP 33741 17840715, rowP 673110 12072668, rowP 3239374 6867531, rowP 7425474 2848113, rowP 12730532 495344, rowP 18519785 90741, rowP 24100536 1682715, rowP 28805034 5080781, rowP 32070374 9878355, rowP 33505851 15501393, rowP 32939707 21277087, rowP 30439682 26514360, rowP 26304910 30586561, rowP 21030126 33006440, rowP 15246472 33484453, rowP 9645974 31963406, rowP 4898747 28625294, rowP 1572807 23869531, rowP 66111 18265156, rowP 558939 12482745]⟩
def rowsW_row39 : TRow := ⟨395, [rowP 32505578 22616187, rowP 29490158 27725095, rowP 24885200 31465155, rowP 19266476 33368736, rowP 13336512 33197829, rowP 7836749 30973801, rowP 3454841 26974730, rowP 738670 21700633, rowP 27848 15810945, rowP 1411252 10042073, rowP 4715909 5115317, rowP 9528629 1646684, rowP 15247663 69868, rowP 21157940 582024, rowP 26520483 3119114, rowP 30664794 7363920, rowP 33072699 12785698, rowP 33443128 18706549, rowP 31729768 24386168, rowP 28146843 29114417, rowP 23142338 32300108, rowP 17341983 33544923, rowP 11471013 32693220, rowP 6263494 29851489, rowP 2370538 25375042, rowP 278893 19823582, rowP 250085 13891225, rowP 2287715 8319712, rowP 6137012 3805668, rowP 11316687 913496, rowP 17179108 4814, rowP 22991280 1193237, rowP 28026487 4330173, rowP 31655164 9023402, rowP 33423605 14686114, rowP 33110696 20610283, rowP 30755561 26055191, rowP 26652671 30340046, rowP 21315022 32929097, rowP 15409997 33498630, rowP 9675919 31977432, rowP 4829739 28555704, rowP 1477388 23661275, rowP 38023 17906111, rowP 691610 12009797, rowP 3356431 6709569, rowP 7699293 2668130, rowP 13177197 390793, rowP 19105221 162302, rowP 24742168 2011224, rowP 29383233 5706384, rowP 32448128 10785765, rowP 33553640 16614275, rowP 32561544 22463158, rowP 29595885 27601110, rowP 25027468 31385717, rowP 19427496 33343778, rowP 13496151 33230470, rowP 7975048 31059961, rowP 3554507 27103636, rowP 787243 21856167, rowP 19254 15973661, rowP 1346565 10191625, rowP 4603218 5233007]⟩
def rowsW_row40 : TRow := ⟨501, [rowP 32459481 22738886, rowP 29317553 27922390, rowP 24538757 31651134, rowP 18746860 33438412, rowP 12697869 33050934, rowP 7181348 30539276, rowP 2917359 26231281, rowP 462472 20689263, rowP 137119 14636613, rowP 1983769 8863372, rowP 5761381 4123111, rowP 10976871 1034567, rowP 16949469 884, rowP 22899583 1156985, rowP 28050555 4351968, rowP 31730039 9168795, rowP 33457757 14978737, rowP 33008193 21023431, rowP 30440029 26513873, rowP 26088482 30733407, rowP 20521552 33131265, rowP 14465880 33394457, rowP 8711903 31488630, rowP 4010677 27662548, rowP 975844 22415623, rowP 3537 16432727, rowP 1220667 10494797, rowP 4468367 5376899, rowP 9322718 1747064, rowP 15150092 79088, rowP 21189852 590690, rowP 26653637 3215089, rowP 30828271 7609729, rowP 33168846 13200985, rowP 33369850 19259040, rowP 31405047 24993146, rowP 27530899 29654842, rowP 22253092 32635644, rowP 16260529 33546473, rowP 10335407 32268441, rowP 5251124 28968367, rowP 1671320 24077004, rowP 63263 18232812, rowP 636848 12198623, rowP 3317206 6762071, rowP 7754476 2632777, rowP 13369468 349731, rowP 19429267 210936, rowP 25142898 2234508, rowP 29764572 6156314, rowP 32691029 11464447, rowP 33540285 17466047, rowP 32201486 23377734, rowP 28849385 28427867, rowP 23921525 31957262, rowP 18061131 33505232, rowP 12033150 32869724, rowP 6624403 30133689, rowP 2540885 25654257, rowP 315610 20016121, rowP 239038 13955217, rowP 2321166 8262662, rowP 6290216 3681498, rowP 11628116 809694]⟩
def rowsW_row41 : TRow := ⟨632, [rowP 32412428 22861220, rowP 29141886 28116964, rowP 24188049 31828944, rowP 18225321 33491819, rowP 12065451 32879211, rowP 6547028 30074518, rowP 2421318 25459564, rowP 249982 19662617, rowP 328623 13472859, rowP 2646533 7732948, rowP 6888158 3224300, rowP 12476054 560712, rowP 18649500 104797, rowP 24568057 1918623, rowP 29425989 5755260, rowP 32561950 11092398, rowP 33549016 17203453, rowP 32252813 23256480, rowP 28849801 28427437, rowP 23803257 32012363, rowP 17800207 33523214, rowP 11657889 32754308, rowP 6212503 29810320, rowP 2205370 25092040, rowP 182011 19241800, rowP 417881 13056038, rowP 2880870 7376867, rowP 7235671 2977436, rowP 12889434 456672, rowP 19072470 157745, rowP 24943035 2121351, rowP 29701927 6080169, rowP 32701281 11495255, rowP 33532774 17629414, rowP 32083207 23647557, rowP 28549922 28730389, rowP 23413930 32185947, rowP 17374433 33543799, rowP 11253632 32619090, rowP 5884798 29537710, rowP 1998830 24719148, rowP 124753 18819391, rowP 517701 12641618, rowP 3124178 7026855, rowP 7589344 2739481, rowP 13305324 363168, rowP 19493958 221422, rowP 25312742 2333540, rowP 29969521 6411983, rowP 32830333 11901522, rowP 33505715 18054826, rowP 31903721 24034199, rowP 28242443 29025625, rowP 23020318 32349584, rowP 16948273 33553559, rowP 10852941 32473646, rowP 5564124 29256861, rowP 1801829 24341129, rowP 78245 18395664, rowP 628017 12229869, rowP 3376299 6683137, rowP 7948948 2510587, rowP 13723455 280260, rowP 19913693 295787]⟩
def rowsW_row42 : TRow := ⟨794, [rowP 32364420 22983184, rowP 28963200 28308770, rowP 23833271 31998485, rowP 17702367 33528904, rowP 11440221 32682921, rowP 5935183 29580547, rowP 1968200 24661887, rowP 102031 18624704, rowP 601412 12325435, rowP 3395499 6657698, rowP 8087922 2425520, rowP 14013013 229280, rowP 20330235 380538, rowP 26143423 2857836, rowP 30627917 7309743, rowP 33147545 13104710, rowP 33344870 19420661, rowP 31191900 25361611, rowP 26994057 30084775, rowP 21346847 32920122, rowP 15051388 33465430, rowP 9000756 31643340, rowP 4053295 27712334, rowP 910856 22230068, rowP 19225 15974258, rowP 1504891 9832356, rowP 5157095 4675654, rowP 10457735 1235686, rowP 16654860 446, rowP 22869341 1145166, rowP 28219591 4507456, rowP 31946621 9610339, rowP 33521711 15729919, rowP 32721420 21998068, rowP 29659277 27525586, rowP 24769679 31528334, rowP 18746266 33438482, rowP 12443523 32985056, rowP 6755559 30232378, rowP 2489272 25570944, rowP 249880 19662028, rowP 355062 13343871, rowP 2789899 7512771, rowP 7208982 2995928, rowP 12985420 434105, rowP 19299763 190723, rowP 25256257 2300309, rowP 30009910 6463594, rowP 32886367 12089975, rowP 33477572 18381290, rowP 31699658 24445050, rowP 27804839 29421048, rowP 22345636 32603386, rowP 16096495 33540616, rowP 9943921 32099783, rowP 4760721 28485283, rowP 1282187 23209871, rowP 1784 17021921, rowP 1101152 10799256, rowP 4424333 5424627, rowP 9499899 1660481, rowP 15607829 40803, rowP 21881649 795359, rowP 27431351 3817109]⟩
def rowsW_row43 : TRow := ⟨991, [rowP 32315460 23104768, rowP 28781540 28497761, rowP 23474618 32159666, rowP 17178510 33549632, rowP 10823133 32462364, rowP 5347155 29058449, rowP 1559361 23840635, rowP 19197 17579576, rowP 954139 11200011, rowP 4226099 5644181, rowP 9351820 1732666, rowP 15574249 43183, rowP 21974352 825264, rowP 27606854 3963399, rowP 31639853 8994093, rowP 33477687 15174331, rowP 32848913 21591309, rowP 29846401 27297261, rowP 24913611 31449436, rowP 18779101 33434569, rowP 12348918 32959464, rowP 6572782 30094291, rowP 2303808 25262229, rowP 172511 19176956, rowP 493676 12737249, rowP 3219869 6894233, rowP 7948440 2510902, rowP 13980993 234661, rowP 20426539 401703, rowP 26333092 2987357, rowP 30828271 7609729, rowP 33248154 13586111, rowP 33235331 20033808, rowP 30791696 26000517, rowP 26278167 30604974, rowP 20361376 33167114, rowP 13915217 33308517, rowP 7891765 31008300, rowP 3180667 26606195, rowP 477736 20752382, rowP 182187 14311449, rowP 2337672 8234701, rowP 6625831 3419657, rowP 12413319 577482, rowP 18845340 127956, rowP 24971905 2137474, rowP 29888141 6309236, rowP 32867934 12027085, rowP 33471179 18446514, rowP 31608778 24619392, rowP 27555801 29634006, rowP 21910862 32749712, rowP 15507699 33506331, rowP 9292039 31792112, rowP 4181917 27860240, rowP 932080 22291440, rowP 22521 15908206, rowP 1587577 9653323, rowP 5396095 4450616, rowP 10885568 1068509, rowP 17245220 6528, rowP 23535748 1421526, rowP 28828063 5104510, rowP 32340505 10511517]⟩
def rowsW_row44 : TRow := ⟨1232, [rowP 32265553 23225966, rowP 28596948 28683890, rowP 23112285 32312397, rowP 16654262 33553981, rowP 10215130 32217876, rowP 4784239 28509371, rowP 1196024 22998264, rowP 1802 16531315, rowP 1385060 10102148, rowP 5133267 4698580, rowP 10670523 1150851, rowP 17146050 4054, rowP 23564907 1434392, rowP 28940860 5222099, rowP 32447914 10785206, rowP 33547223 17268964, rowP 32069882 23677166, rowP 28242879 29025217, rowP 22654219 32491407, rowP 16162579 33543169, rowP 9765376 32018905, rowP 4445516 28152811, rowP 1020376 22538898, rowP 16217 16039725, rowP 1587323 9653864, rowP 5492300 4362480, rowP 11131163 978574, rowP 17637521 22071, rowP 24011696 1639935, rowP 29274320 5583586, rowP 32616810 11247097, rowP 33525605 17760290, rowP 31861071 24122437, rowP 27878958 29356019, rowP 22191104 32656913, rowP 15671425 33517950, rowP 9321647 31806836, rowP 4117390 27786475, rowP 858268 22074582, rowP 45034 15548769, rowP 1802638 9211701, rowP 5861031 4037047, rowP 11596655 819873, rowP 18128253 54486, rowP 24452269 1858485, rowP 29597042 5954691, rowP 32772095 11713739, rowP 33489594 18250771, rowP 31639298 24561397, rowP 27505497 29676012, rowP 21723336 32808774, rowP 15181221 33478347, rowP 8884325 31581852, rowP 3800142 27410679, rowP 709839 21605714, rowP 88229 15058868, rowP 2030821 8776039, rowP 6239141 3722562, rowP 12066598 674885, rowP 18617824 101271, rowP 24886247 2089854, rowP 29908748 6335097, rowP 32913636 12184732, rowP 33439223 18739986]⟩
def rowsW_row45 : TRow := ⟨1533, [rowP 32214700 23346771, rowP 28409471 28867112, rowP 22746473 32456595, rowP 16130133 33541948, rowP 9617138 31949831, rowP 4247669 27934519, rowP 879273 22137291, rowP 49914 15484014, rowP 1892047 9037272, rowP 6111467 3826664, rowP 12034297 684369, rowP 18714612 112238, rowP 25085508 2201645, rowP 30129499 6618894, rowP 33041018 12658513, rowP 33355069 19355923, rowP 31021497 25641493, rowP 26412993 30511362, rowP 20265573 33187771, rowP 13561033 33243276, rowP 7370145 30669012, rowP 2681645 25876110, rowP 244328 19630037, rowP 447452 12928345, rowP 3258578 6841350, rowP 8228745 2341197, rowP 14564175 146598, rowP 21253046 608050, rowP 27227090 3651854, rowP 31532199 8791890, rowP 33480813 15207250, rowP 32761721 21873346, rowP 29489768 27725548, rowP 24187513 31829208, rowP 17701770 33528937, rowP 11068368 32553275, rowP 5346718 29058042, rowP 1450614 23601457, rowP 2299 17054983, rowP 1233080 10464148, rowP 4946391 4881562, rowP 10549185 1198814, rowP 17146648 4067, rowP 23685109 1488135, rowP 29120322 5413998, rowP 32584236 11154664, rowP 33523635 17793298, rowP 31788489 24269656, rowP 27655915 29549407, rowP 21785921 32789331, rowP 15115995 33471985, rowP 8711379 31488342, rowP 3594946 27155209, rowP 583833 21164621, rowP 158940 14473328, rowP 2388127 8149985, rowP 6915373 3204484, rowP 13017638 426663, rowP 19720340 260164, rowP 25953001 2731578, rowP 30720210 7446199, rowP 33260605 13651062, rowP 33168464 20355198, rowP 30458501 26487901]⟩
def rowsW_row46 : TRow := ⟨1897, [rowP 32162905 23467174, rowP 28219154 29047383, rowP 22377381 32592181, rowP 15606637 33513545, rowP 9030071 31658638, rowP 3738624 27335156, rowP 610058 21260293, rowP 163347 14441763, rowP 2472593 8010645, rowP 7154732 3033752, rowP 13433078 336664, rowP 20266158 366784, rowP 26520483 3119114, rowP 31158565 8137091, rowP 33411027 14588316, rowP 32904224 21402643, rowP 29722225 27449690, rowP 24392869 31726356, rowP 17800207 33523214, rowP 11037848 32542197, rowP 5227552 28946038, rowP 1333148 23331279, rowP 651 16629313, rowP 1451101 9951881, rowP 5443891 4406656, rowP 11316687 913496, rowP 18095291 51856, rowP 24655249 1964668, rowP 29908375 6334629, rowP 32983267 12436837, rowP 33369850 19259040, rowP 31003999 25669550, rowP 26278167 30604974, rowP 19976289 33246608, rowP 13143739 33156252, rowP 6913922 30348892, rowP 2320256 25290223, rowP 124753 18819391, rowP 691610 12009797, rowP 3926794 5991037, rowP 9293644 1761519, rowP 15901891 22849, rowP 22655339 1063443, rowP 28433707 4710684, rowP 32278462 10359556, rowP 33551824 17073009, rowP 32042565 23737394, rowP 28001045 29247205, rowP 22097683 32688457, rowP 15311746 33490305, rowP 8768906 31519737, rowP 3554507 27103636, rowP 533531 20974558, rowP 207105 14149213, rowP 2629377 7759808, rowP 7398534 2866237, rowP 13723455 280260, rowP 20554943 430847, rowP 26759770 3293018, rowP 31308661 8391987, rowP 33447034 14881922, rowP 32820168 21686254, rowP 29532050 27676260, rowP 24128122 31858301]⟩
def rowsW_row47 : TRow := ⟨2335, [rowP 32110170 23587170, rowP 28026044 29224658, rowP 22005214 32719079, rowP 15084283 33468799, rowP 8454823 31344740, rowP 3258224 26712599, rowP 389181 20369890, rowP 341656 13408632, rowP 3123830 7027341, rowP 8256699 2324680, rowP 14856540 110303, rowP 21787062 765457, rowP 27855043 4177345, rowP 32015760 9758546, rowP 33552868 16548146, rowP 32201722 23377184, rowP 28194948 29069911, rowP 22222391 32646212, rowP 15312342 33490358, rowP 8654498 31457013, rowP 3395138 26896256, rowP 439762 20593311, rowP 297194 13633351, rowP 2991982 7214669, rowP 8060164 2442363, rowP 14629155 138081, rowP 21567977 698547, rowP 27681976 4027267, rowP 31918510 9551138, rowP 33548176 16319118, rowP 32290397 23165969, rowP 28361724 28912871, rowP 22438553 32570386, rowP 15540673 33508801, rowP 8855688 31566549, rowP 3534547 27078027, rowP 493388 20816021, rowP 255805 13858657, rowP 2862703 7403778, rowP 7865254 2562719, rowP 14402171 168960, rowP 21347998 634634, rowP 27506876 3879566, rowP 31818436 9345078, rowP 33540358 16090176, rowP 32376181 22953562, rowP 28526340 28753570, rowP 22653659 32491616, rowP 15769235 33524124, rowP 9058355 31673328, rowP 3676425 27257877, rowP 550051 21037978, rowP 217497 14084506, rowP 2736019 7594636, rowP 7672005 2685725, rowP 14175629 202936, rowP 21127167 573731, rowP 27329776 3734270, rowP 31715558 9140404, rowP 33529415 15861363, rowP 32459056 22740004, rowP 28688765 28592035, rowP 22867670 32409916, rowP 15997985 33536326]⟩
def rowsW_row48 : TRow := ⟨2859, [rowP 32056500 23706749, rowP 27830187 29398895, rowP 21630175 32837221, rowP 14563582 33407754, rowP 7892272 31008616, rowP 2807523 26068215, rowP 217305 19468745, rowP 584145 12388655, rowP 3842540 6092220, rowP 9410645 1703775, rowP 16294178 6955, rowP 23263967 1304755, rowP 29075434 5365432, rowP 32690840 11463880, rowP 33464593 18511117, rowP 31258525 25248735, rowP 26466568 30473617, rowP 19944410 33252769, rowP 12856694 33089925, rowP 6469055 30014164, rowP 1922117 24574716, rowP 27814 17742889, rowP 1124408 10738625, rowP 5016081 4812655, rowP 11007910 1023166, rowP 18029948 46835, rowP 24828288 2058004, rowP 30188971 6697543, rowP 33154751 13136983, rowP 33196039 20226449, rowP 30305461 26699995, rowP 24999180 31401656, rowP 18224725 33491871, rowP 11191792 32597393, rowP 5156233 28877949, rowP 1195802 22997708, rowP 17703 16006691, rowP 1832305 9153265, rowP 6315580 3661227, rowP 12666962 511276, rowP 19752301 265891, rowP 26306386 2968889, rowP 31158873 8137603, rowP 33443266 14849070, rowP 32751646 21904841, rowP 29207515 28044985, rowP 23443738 32173074, rowP 16489538 33551965, rowP 9586708 31935434, rowP 3967867 27612140, rowP 636358 21354082, rowP 187079 14278746, rowP 2700256 7649554, rowP 7727119 2650265, rowP 14370033 173588, rowP 21442791 661776, rowP 27682430 4027656, rowP 31974754 9670191, rowP 33553293 16581808, rowP 32136173 23528318, rowP 27976445 29269302, rowP 21816900 32779608, rowP 14757432 33432408, rowP 8058631 31111136]⟩
def rowsW_row49 : TRow := ⟨3485, [rowP 32001897 23825906, rowP 27631632 29570050, rowP 21252470 32946541, rowP 14045043 33330469, rowP 7343278 30650780, rowP 2387512 25403420, rowP 94942 18559552, rowP 889869 11385816, rowP 4625170 5209901, rowP 10609529 1174824, rowP 17735382 27383, rowP 24683901 1979942, rowP 30169078 6671129, rowP 33175736 13232714, rowP 33147414 20450304, rowP 30089353 26988091, rowP 24567528 31636085, rowP 17603899 33534052, rowP 10487271 32330722, rowP 4534763 28248804, rowP 848046 22043764, rowP 109444 14864010, rowP 2455654 8038345, rowP 7452449 2830040, rowP 14175038 203029, rowP 21379230 643510, rowP 27731697 4069961, rowP 32056747 9848226, rowP 33553915 16908884, rowP 31946110 23945173, rowP 27530899 29654842, rowP 21125435 32981165, rowP 13915217 33308517, rowP 7234688 30576315, rowP 2320256 25290223, rowP 81468 18428574, rowP 932670 11261297, rowP 4716325 5114887, rowP 10732167 1126900, rowP 17866806 35418, rowP 24799787 2042450, rowP 30247979 6776540, rowP 33203049 13361520, rowP 33118083 20578665, rowP 30008807 27092251, rowP 24450674 31696767, rowP 17472365 33540024, rowP 10365400 32280879, rowP 4445111 28152371, rowP 807204 21918589, rowP 124972 14733259, rowP 2524678 7926218, rowP 7562194 2757288, rowP 14305194 183118, rowP 21505707 680124, rowP 27831087 4156324, rowP 32110656 9968354, rowP 33552365 17040544, rowP 31889388 24063999, rowP 27429504 29738841, rowP 20998131 33014791, rowP 13785566 33285547, rowP 7126685 30500999, rowP 2253891 25176502]⟩
def rowsW_row50 : TRow := ⟨4228, [rowP 31946365 23944633, rowP 27430428 29738082, rowP 20872307 33046979, rowP 13529172 33237021, rowP 6808676 30271777, rowP 1999113 24719674, rowP 22459 17645031, rowP 1257632 10404030, rowP 5467853 4384746, rowP 11846039 741054, rowP 19169514 171437, rowP 26034393 2785088, rowP 31124705 8080980, rowP 33464655 15043909, rowP 32605682 22339107, rowP 28712449 28568110, rowP 22531274 32536841, rowP 15247067 33484508, rowP 8256184 31229447, rowP 2898752 26203945, rowP 201772 19371373, rowP 682245 12041510, rowP 4248066 5619465, rowP 10215680 1336321, rowP 17441117 13140, rowP 24539287 1903573, rowP 30149495 6645230, rowP 33196285 13329152, rowP 33095598 20674056, rowP 29866736 27271949, rowP 24128660 31858039, rowP 16981338 33553190, rowP 9794887 32032446, rowP 3946923 27587329, rowP 558480 21069953, rowP 279111 13729673, rowP 3162369 6973597, rowP 8655545 2096839, rowP 15705616 34257, rowP 22961108 1181240, rowP 29031171 5317916, rowP 32752194 11651298, rowP 33410871 18967300, rowP 30880936 25863471, rowP 25647368 31017839, rowP 18713424 33442331, rowP 11408315 32672180, rowP 5132406 28855021, rowP 1088764 22722590, rowP 52543 15450452, rowP 2222381 8432650, rowP 7182329 3014471, rowP 13981582 234561, rowP 21316748 625819, rowP 27781702 4113241, rowP 32137136 10028302, rowP 33548127 17237106, rowP 31744195 24357750, rowP 27071147 30025233, rowP 20424788 33153118, rowP 13079204 33141802, rowP 6442514 29993453, rowP 1786950 24311599, rowP 4966 17185430]⟩
def rowsW_row51 : TRow := ⟨5101, [rowP 31889908 24062922, rowP 27226622 29902949, rowP 20489895 33138480, rowP 13016473 33127500, rowP 6289283 29872186, rowP 1643179 24018480, rowP 72 16727914, rowP 1685998 9447131, rowP 6366425 3620832, rowP 13112631 405111, rowP 20585989 438053, rowP 27303583 3713121, rowP 31932466 9580455, rowP 33554142 16875818, rowP 31846827 24151616, rowP 27149299 29964135, rowP 20393673 33160018, rowP 12920445 33105115, rowP 6212503 29810320, rowP 1600882 23929410, rowP 651 16629313, rowP 1729339 9358564, rowP 6443927 3559873, rowP 13208916 383857, rowP 20681951 460720, rowP 27380181 3775212, rowP 31974501 9669649, rowP 33553272 16974417, rowP 31803227 24240055, rowP 27071619 30024866, rowP 20297326 33180989, rowP 12824550 33082166, rowP 6136088 29748005, rowP 1559110 23840093, rowP 1810 16530717, rowP 1773200 9270253, rowP 6521786 3499371, rowP 13305324 363168, rowP 20777778 483951, rowP 27456413 3837752, rowP 32016010 9759089, rowP 33551824 17073009, rowP 31759107 24328236, rowP 26993582 30085139, rowP 20200858 33201394, rowP 12728791 33058654, rowP 6060040 29685241, rowP 1517863 23750532, rowP 3549 16432130, rowP 1817578 9182202, rowP 6599999 3439328, rowP 13401852 343047, rowP 20873467 507744, rowP 27532276 3900739, rowP 32056994 9848771, rowP 33549796 17171591, rowP 31714469 24416157, rowP 26915193 30144952, rowP 20104271 33221232, rowP 12633173 33034580, rowP 5984363 29622032, rowP 1477143 23660729, rowP 5867 16333554, rowP 1862474 9094413]⟩
def rowsW_row52 : TRow := ⟨6144, [rowP 31832527 24180766, rowP 27020265 30064612, rowP 20105443 33220995, rowP 12507446 33002013, rowP 5785891 29452616, rowP 1320493 23301378, rowP 27848 15810945, rowP 2173296 8518856, rowP 7316446 2921935, rowP 14401579 169045, rowP 21974352 825264, rowP 28480324 4755892, rowP 32584035 11154100, rowP 33443128 18706549, rowP 30881260 25862968, rowP 25424297 31154383, rowP 18192374 33494641, rowP 10669966 32403363, rowP 4401174 28104553, rowP 672775 21480615, rowP 250085 13891225, rowP 3219869 6894233, rowP 8972529 1925891, rowP 16327233 6035, rowP 23774303 1528749, rowP 29785102 6181469, rowP 33125813 13009145, rowP 33110696 20610283, rowP 29742855 27424618, rowP 23713597 32053393, rowP 16260529 33546473, rowP 8913519 31597379, rowP 3180667 26606195, rowP 238737 19597446, rowP 691610 12009797, rowP 4446327 5400742, rowP 10732167 1126900, rowP 18258857 65551, rowP 25481414 2434555, rowP 30917287 7747633, rowP 33450670 14914187, rowP 32561544 22463158, rowP 28432417 28844993, rowP 21910862 32749712, rowP 14335539 33375806, rowP 7261411 30594757, rowP 2140564 24977423, rowP 24138 17676858, rowP 1346565 10191625, rowP 5836395 4058197, rowP 12572014 535564, rowP 20170822 346804, rowP 27073035 3530666, rowP 31861856 9433606, rowP 33554299 16843947, rowP 31802961 24240590, rowP 26967333 30105249, rowP 20040012 33234103, rowP 12442945 32984901, rowP 5735562 29408797, rowP 1294665 23239847, rowP 31824 15744332, rowP 2206259 8460834, rowP 7371630 2884414]⟩
def rowsW_row53 : TRow := ⟨7360, [rowP 31774228 24298159, rowP 26811408 30223031, rowP 19719163 33294477, rowP 12002588 32860683, rowP 5299269 29013707, rowP 1031763 22569943, rowP 105705 14896865, rowP 2717621 7622829, rowP 8313219 2291507, rowP 15705019 34295, rowP 23324357 1330212, rowP 29554281 5904241, rowP 33072699 12785698, rowP 33132941 20514222, rowP 29722225 27449690, rowP 23564360 32120280, rowP 15966150 33534815, rowP 8540062 31393107, rowP 2862035 26149661, rowP 137043 18917225, rowP 943375 11230644, rowP 5109913 4721137, rowP 11752448 770133, rowP 19461323 216100, rowP 26600585 3176613, rowP 31655164 9023402, rowP 33552393 16515680, rowP 31889648 24063460, rowP 27019792 30064977, rowP 19976289 33246608, rowP 12253889 32933159, rowP 5491415 29191147, rowP 1123977 22814691, rowP 78419 15156981, rowP 2576625 7843113, rowP 8088434 2425210, rowP 15444148 53044, rowP 23082762 1230027, rowP 29383233 5706384, rowP 33008496 12532157, rowP 33189209 20258803, rowP 29887022 27246597, rowP 23802715 32012613, rowP 16227478 33545422, rowP 8768906 31519737, rowP 3009831 26365442, rowP 172425 19176364, rowP 858835 11478147, rowP 4923391 4904481, rowP 11503528 850408, rowP 19202830 176271, rowP 26387375 3025132, rowP 31532484 8792416, rowP 33546277 16254208, rowP 32001395 23826991, rowP 27225686 29903694, rowP 20232637 33194738, rowP 12506290 33001708, rowP 5686304 29365570, rowP 1219996 23057971, rowP 55190 15417491, rowP 2439079 8065567, rowP 7865760 2562401, rowP 15183602 75857]⟩
def rowsW_row54 : TRow := ⟨8773, [rowP 31715014 24415092, rowP 26600100 30378168, rowP 19331267 33358886, rowP 11502393 32703647, rowP 4830159 28556129, rowP 777623 21825782, rowP 233409 13988407, rowP 3316849 6762550, rowP 9351820 1732666, rowP 17015000 1685, rowP 24626039 1949169, rowP 30516022 7148084, rowP 33393419 14458433, rowP 32627287 22277234, rowP 28385620 28890015, rowP 21598512 32846754, rowP 13754211 33279834, rowP 6572782 30094291, rowP 1628936 23988638, rowP 6740 16301695, rowP 2061901 8719022, rowP 7343772 2903315, rowP 14694168 129817, rowP 22501326 1006688, rowP 29053325 5341652, rowP 32913473 12184157, rowP 33235331 20033808, rowP 29948326 27169368, rowP 23773216 32026181, rowP 16064054 33539267, rowP 8511270 31376843, rowP 2771008 26013076, rowP 101966 18624109, rowP 1089400 10830164, rowP 5516791 4340262, rowP 12413319 577482, rowP 20266743 366909, rowP 27354999 3754717, rowP 32123804 9998042, rowP 33527476 17727875, rowP 31258223 25249251, rowP 25813638 30912917, rowP 18387585 33476967, rowP 10608417 32379167, rowP 4181917 27860240, rowP 517259 20911075, rowP 418014 13055455, rowP 3905944 6015926, rowP 10216231 1336087, rowP 17965182 42111, rowP 25453640 2417737, rowP 31039570 7942047, rowP 33498113 15403694, rowP 32290170 23166521, rowP 27680613 29528329, rowP 20680206 33094128, rowP 12823969 33082025, rowP 5834582 29494674, rowP 1244649 23118694, rowP 60629 15352181, rowP 2542151 7898144, rowP 8145075 2391072, rowP 15640818 38530, rowP 23385745 1356375]⟩
def rowsW_row55 : TRow := ⟨10416, [rowP 31654888 24531559, rowP 26386395 30529984, rowP 18941969 33414187, rowP 11007348 32531060, rowP 4379276 28080581, rowP 558633 21070530, rowP 410579 13088288, rowP 3968640 5941378, rowP 10427116 1248171, rowP 18323530 71411, rowP 25869791 2677569, rowP 31357100 8476496, rowP 33542892 16155065, rowP 31932209 23974516, rowP 26889781 30164187, rowP 19557429 33322468, rowP 11595518 32734188, rowP 4806966 28532559, rowP 728997 21669012, rowP 285039 13697750, rowP 3575624 6423813, rowP 9855620 1494333, rowP 17702964 25560, rowP 25340679 2350086, rowP 31039256 7941539, rowP 33508289 15533771, rowP 32188683 23407572, rowP 27379255 29779974, rowP 20169066 33207989, rowP 12190815 32915366, rowP 5251124 28968367, rowP 921438 22260764, rowP 182187 14311449, rowP 3200768 6920489, rowP 9293644 1761519, rowP 17081125 2752, rowP 24799787 2042450, rowP 30701792 7418736, rowP 33450670 14914187, rowP 32423957 22831508, rowP 27854145 29377875, rowP 20776036 33070908, rowP 12792421 33074344, rowP 5711137 29387405, rowP 1135691 22844973, rowP 102163 14928539, rowP 2844589 7430725, rowP 8741964 2049361, rowP 16458868 3020, rowP 24247859 1755083, rowP 30345174 6908807, rowP 33370115 14297165, rowP 32637707 22247114, rowP 28313797 28958442, rowP 21377505 32911412, rowP 13399509 33210903, rowP 6186372 29789095, rowP 1371460 23420835, rowP 45078 15548172, rowP 2507575 7953818, rowP 8201337 2357462, rowP 15837048 26363, rowP 23685654 1488381, rowP 29969891 6412453]⟩
def rowsW_row56 : TRow := ⟨12308, [rowP 31593853 24647553, rowP 26170344 30678443, rowP 18551481 33460349, rowP 10517938 32343089, rowP 3947308 27587787, rowP 375272 20305847, rowP 636685 12199199, rowP 4670447 5162520, rowP 11533793 840418, rowP 19622627 243051, rowP 27046434 3510033, rowP 32070128 9877810, rowP 33519576 17858109, rowP 31056015 25585783, rowP 25255225 31254727, rowP 17472962 33539999, rowP 9528090 31907488, rowP 3277477 26738744, rowP 182011 19241800, rowP 965162 11168835, rowP 5443891 4406656, rowP 12571435 535713, rowP 20681951 460720, rowP 27879855 4199204, rowP 32482860 10877409, rowP 33415156 18934512, rowP 30458847 26487413, rowP 24304879 31770856, rowP 16391553 33549998, rowP 8568363 31409021, rowP 2663739 25848310, rowP 57704 18167512, rowP 1359339 10161775, rowP 6264426 3702192, rowP 13626553 298493, rowP 21725050 746186, rowP 28667143 4940637, rowP 32830333 11901522, rowP 33241603 20001951, rowP 29804831 27348697, rowP 23323256 32224686, rowP 15311746 33490305, rowP 7642744 30849757, rowP 2108643 24920186, rowP 2868 17087448, rowP 1817578 9182202, rowP 7128642 3052056, rowP 14694761 129742, rowP 22747590 1098261, rowP 29405028 5731252, rowP 33111105 12945895, rowP 32999640 21055991, rowP 29096684 28166055, rowP 22314433 32614330, rowP 14238028 33361169, rowP 6755080 30232020, rowP 1614496 23958227, rowP 17730 16006094, rowP 2337976 8234187, rowP 8032948 2458949, rowP 15771623 30163, rowP 23745323 1515484, rowP 30090444 6567763, rowP 33324009 14006186]⟩
def rowsW_row57 : TRow := ⟨14472, [rowP 31531915 24763067, rowP 25952000 30823507, rowP 18160018 33497348, rowP 10034640 32139919, rowP 3534914 27078499, rowP 227945 19533411, rowP 911050 11323797, rowP 5419532 4429018, rowP 12666382 511422, rowP 20904366 515555, rowP 28147282 4440419, rowP 32648844 11339718, rowP 33323713 19550014, rowP 30009175 27091780, rowP 23504375 32146676, rowP 15377638 33495952, rowP 7588344 30814295, rowP 2014511 24748260, rowP 8 16760383, rowP 2030536 8776565, rowP 7616529 2721726, rowP 15411188 55704, rowP 23535201 1421285, rowP 30029845 6489223, rowP 33329243 14037625, rowP 32637902 22246549, rowP 28122505 29136802, rowP 20871727 33047125, rowP 12633752 33034727, rowP 5394777 29102599, rowP 900139 22198786, rowP 233509 13987818, rowP 3555611 6449381, rowP 10065480 1401014, rowP 18193566 59891, rowP 25980166 2749362, rowP 31547909 8820987, rowP 33554398 16810880, rowP 31515861 24792657, rowP 25923796 30841889, rowP 18126465 33500089, rowP 10003827 32126358, rowP 3514271 27051906, rowP 222448 19500198, rowP 922025 11291972, rowP 5444332 4406252, rowP 12699029 503206, rowP 20936988 523869, rowP 28172014 4463259, rowP 32659723 11371577, rowP 33318115 19583210, rowP 29988451 27118310, rowP 23473521 32160143, rowP 15344094 33493110, rowP 7560196 30795829, rowP 1998547 24718621, rowP 75 16726718, rowP 2046619 8746991, rowP 7644750 2703372, rowP 15444744 52997, rowP 23566001 1434876, rowP 30050462 6515836, rowP 33334707 14070843, rowP 32626895 22278364]⟩
def rowsW_row58 : TRow := ⟨16933, [rowP 31469076 24878093, rowP 25731415 30965143, rowP 17767796 33525162, rowP 9557925 31921747, rowP 3142725 26553495, rowP 116974 18754921, rowP 1232855 10464702, rowP 6212967 3743734, rowP 13819286 262809, rowP 22160928 887262, rowP 29164212 5461859, rowP 33088166 12849383, rowP 32957319 21213341, rowP 28804200 28474507, rowP 21661247 32827798, rowP 13304154 33191015, rowP 5810443 29473864, rowP 1043003 22600404, rowP 186990 14279337, rowP 3455204 6579226, rowP 10035187 1414272, rowP 18291196 68450, rowP 26170839 2876323, rowP 31715286 9139871, rowP 33546221 17302016, rowP 31208487 25333698, rowP 25283227 31238292, rowP 17243427 33547953, rowP 9087729 31688512, rowP 2843590 26122217, rowP 63263 18232812, rowP 1437920 9981555, rowP 6625831 3419657, rowP 14337313 178365, rowP 22655339 1063443, rowP 29512101 5854868, rowP 33203049 13361520, rowP 32810637 21717293, rowP 28432417 28844993, rowP 21156786 32972719, rowP 12792421 33074344, rowP 5418652 29124604, rowP 868550 22105380, rowP 273244 13761608, rowP 3780722 6167497, rowP 10519047 1210896, rowP 18813114 123985, rowP 26601070 3176963, rowP 31946876 9610880, rowP 33521599 17826302, rowP 30933773 25780929, rowP 24826715 31497288, rowP 16718601 33554329, rowP 8625059 31440684, rowP 2558091 25681792, rowP 25910 17709278, rowP 1657999 9505059, rowP 7048630 3108653, rowP 14857728 110166, rowP 23143998 1255004, rowP 29847526 6258567, rowP 33301856 13877000, rowP 32648263 22216409, rowP 28049227 29203669]⟩
def rowsW_row59 : TRow := ⟨19710, [rowP 31405340 24992625, rowP 25508645 31103315, rowP 17375030 33543777, rowP 9088260 31688786, rowP 2771337 26013575, rowP 42603 17972086, rowP 1601137 9624480, rowP 7047656 3109346, rowP 14986808 95806, rowP 23384646 1355904, rowP 30089716 6566814, rowP 33384235 14393544, rowP 32424173 22830950, rowP 27455491 29717440, rowP 19751124 33288752, rowP 11284866 32629946, rowP 4225703 27909803, rowP 382132 20337583, rowP 738845 11853227, rowP 5204456 4630356, rowP 12634911 519409, rowP 21126589 573576, rowP 28503995 4778982, rowP 32877097 12058234, rowP 33125544 20546451, rowP 29185685 28069021, rowP 22066880 32698724, rowP 13592906 33249469, rowP 5934726 29580161, rowP 1054302 22630844, rowP 201957 14181876, rowP 3596055 6397813, rowP 10367057 1272866, rowP 18780288 120005, rowP 26680348 3234582, rowP 32043309 9818669, rowP 33495223 18185477, rowP 30664123 26191501, rowP 24275313 31785663, rowP 15965553 33534786, rowP 7863734 30990759, rowP 2045475 24805340, rowP 1365 16563183, rowP 2255088 8375859, rowP 8229259 2340892, rowP 16393346 4392, rowP 24655777 1964949, rowP 30899786 7720285, rowP 33525710 15795932, rowP 31860809 24122975, rowP 26331617 30568096, rowP 18354668 33480108, rowP 9973588 32112978, rowP 3335540 26816954, rowP 141139 18948832, rowP 1208761 10524360, rowP 6264892 3701818, rowP 14014192 229083, rowP 22471357 995842, rowP 29469729 5805658, rowP 33216385 13426295, rowP 32751463 21905410, rowP 28194072 29070725, rowP 20711777 33086544]⟩
def tableRot : Iz × Iz := rot z0c z0s z0c z0s
def tableSeed0 : Iz × Iz := zpow z0c z0s 13
def rowsBlock0 : List TRow := [rowsW_row0, rowsW_row1, rowsW_row2, rowsW_row3, rowsW_row4, rowsW_row5, rowsW_row6, rowsW_row7, rowsW_row8, rowsW_row9, rowsW_row10, rowsW_row11, rowsW_row12, rowsW_row13, rowsW_row14, rowsW_row15]
def tableSeed1 : Iz × Iz := (⟨18162483739807329763, 18162483739809927443⟩, ⟨3225918678775994053, 3225918678791161906⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep0 : advanceRows tableRot.1 tableRot.2 rowsBlock0.length tableSeed0.1 tableSeed0.2 = tableSeed1 := by rfl
def rowsBlock1 : List TRow := [rowsW_row16, rowsW_row17, rowsW_row18, rowsW_row19, rowsW_row20, rowsW_row21, rowsW_row22, rowsW_row23, rowsW_row24, rowsW_row25, rowsW_row26, rowsW_row27, rowsW_row28, rowsW_row29, rowsW_row30, rowsW_row31]
def tableSeed2 : Iz × Iz := (⟨17618583446526447864, 17618583446534117708⟩, ⟨5465151805617381615, 5465151805643581089⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep1 : advanceRows tableRot.1 tableRot.2 rowsBlock1.length tableSeed1.1 tableSeed1.2 = tableSeed2 := by rfl
def rowsBlock2 : List TRow := [rowsW_row32, rowsW_row33, rowsW_row34, rowsW_row35, rowsW_row36, rowsW_row37, rowsW_row38, rowsW_row39, rowsW_row40, rowsW_row41, rowsW_row42, rowsW_row43, rowsW_row44, rowsW_row45, rowsW_row46, rowsW_row47]
def tableSeed3 : Iz × Iz := (⟨16799751051249966067, 16799751051265385645⟩, ⟨7619103066399372050, 7619103066437001800⟩)
set_option maxRecDepth 100000 in
theorem tableSeedStep2 : advanceRows tableRot.1 tableRot.2 rowsBlock2.length tableSeed2.1 tableSeed2.2 = tableSeed3 := by rfl
def rowsBlock3 : List TRow := [rowsW_row48, rowsW_row49, rowsW_row50, rowsW_row51, rowsW_row52, rowsW_row53, rowsW_row54, rowsW_row55, rowsW_row56, rowsW_row57, rowsW_row58, rowsW_row59]
def rowsTail3 : List TRow := rowsBlock3
def rowsTail2 : List TRow := rowsBlock2 ++ rowsTail3
def rowsTail1 : List TRow := rowsBlock1 ++ rowsTail2
def rowsTail0 : List TRow := rowsBlock0 ++ rowsTail1
def rowsW : List TRow := rowsTail0
set_option maxRecDepth 100000 in
theorem rowsBlockOK0 : rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsBlock0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK1 : rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsBlock1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK2 : rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsBlock2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsBlockOK3 : rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsBlock3 = true := by decide +kernel
theorem rowsTailOK3 : rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsTail3 = true := rowsBlockOK3
theorem rowsTailOK2 : rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsTail2 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 (rowsBlock2 ++ rowsTail3) = true
  rw [rowsOK_append, tableSeedStep2]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsBlock2 && rowsOK 64 tableRot.1 tableRot.2 tableSeed3.1 tableSeed3.2 rowsTail3) = true
  rw [rowsBlockOK2, rowsTailOK3] <;> rfl
theorem rowsTailOK1 : rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsTail1 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 (rowsBlock1 ++ rowsTail2) = true
  rw [rowsOK_append, tableSeedStep1]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsBlock1 && rowsOK 64 tableRot.1 tableRot.2 tableSeed2.1 tableSeed2.2 rowsTail2) = true
  rw [rowsBlockOK1, rowsTailOK2] <;> rfl
theorem rowsTailOK0 : rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsTail0 = true := by
  change rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 (rowsBlock0 ++ rowsTail1) = true
  rw [rowsOK_append, tableSeedStep0]
  change (rowsOK 64 tableRot.1 tableRot.2 tableSeed0.1 tableSeed0.2 rowsBlock0 && rowsOK 64 tableRot.1 tableRot.2 tableSeed1.1 tableSeed1.2 rowsTail1) = true
  rw [rowsBlockOK0, rowsTailOK1] <;> rfl
theorem rows_ok : rowsOK 64 (rot z0c z0s z0c z0s).1 (rot z0c z0s z0c z0s).2 (zpow z0c z0s 13).1 (zpow z0c z0s 13).2 rowsW = true := rowsTailOK0
-- cell [36253/4096, 595/64] (8.8508, 9.2969), G = 60
def cw0 : Cell := ⟨⟨163268997291062591488, 171497073810268487680⟩, [-268655671903256576, -257995129627869184, -247023371094589440, -235765472394477568, -224246521904758784, -212491618665627648, -200525870765441024, -188374393710182400, -176062308803411968, -163614741524119552, -151056819898286080, -138413672880930816, -125710428726624256, -112972213370486784, -100224148806041600, -87491351462019072, -74798930584403968, -62171986617434112, -49635609588793344, -37214877491658752, -24934854676185088, -12820590234697728, -897116399468544, 10810553064751104, 22277424462954496, 33478525763715072, 44388908202459136, 54983647861669888, 65237847265771520, 75126636963430400, 84625177100419072, 93708659000868864, 102352306729648128, 110531378664177664, 118221169043177472, 125397009531142144, 132034270755553280, 138108363858771968, 143594742025814016, 148468902017368064, 152574007497981952, 155651471533146112, 158017564780265472, 159647499912478720, 160516542583275520, 160600012945883136, 159873287170555904, 158311798945087488, 155891040976371712, 152586566477283328, 148373990646218752, 143228992137199616, 137127314524733440, 130044767755042816, 121957229587857408, 112840647034011648, 102671037772070912, 91424491571249152, 79077171688112128, 65605316263280640, 50985239702405120, 35193334049800192, 18206070351593472, 0], 60⟩
-- cell [595/64, 625/64] (9.2969, 9.7656), G = 60
def cw1 : Cell := ⟨⟨171497073810268487680, 180143985094819840000⟩, [-243574082086371328, -233909556130873344, -223963166252466176, -213757622714630144, -203315645873389568, -192659964834086912, -181813316129128448, -170798442384195584, -159638090982359040, -148355012736581632, -136971960553832448, -125511688104443904, -113996948490420224, -102450492911648768, -90895069335257088, -79353421168115712, -67848285923049472, -56402393893437440, -45038466826764288, -33779216595025920, -22647343877718016, -11665536830144512, -856469772697600, 9757198133493760, 20152824199380992, 30307783522910208, 40199470299742208, 49805299129778176, 59102706324733952, 68069151207325696, 76682117411504128, 84919114178494464, 92757677647593472, 100175372142772224, 107149791459278848, 113658560142901248, 119679334763986944, 125189805190414336, 130167695856369664, 134590767020638208, 138320819138854912, 141115312889135104, 143264963849355264, 144747255522394112, 145539715006726144, 145619914254712832, 144965471325650944, 143554051632529408, 141363369181446144, 138371187812073472, 134555322419249152, 129893640176664576, 124364061753212928, 117944562519900160, 110613173746270208, 102347983802073088, 93127139334815744, 82928846454652928, 71731371901452288, 59513044208713728, 46252254860148736, 31927459436822528, 16517178755907584, 0], 60⟩
-- cell [625/64, 10] (9.7656, 10.0000), G = 33
def cw2 : Cell := ⟨⟨180143985094819840000, 184467440737095516160⟩, [-209463565777633280, -200596948965654528, -191472576011173888, -182111575580082176, -172535084682838016, -162764247544102912, -152820214458744832, -142724140661473280, -132497185185988608, -122160509730422784, -111735277518585856, -101242652160163840, -90703796520353792, -80139871574818816, -69572035281420288, -59021441440415744, -48509238560948224, -38056568723341312, -27684566456074240, -17414357592834048, -7267058148442112, 2736226810462208, 12574404293689344, 22226394514718720, 31671132012675072, 40887566774304768, 49854665355952128, 58551411998195712, 66956809744678912, 75049881551503360, 82809671401865216, 90215245411254272, 97245692931604480, 103880127654395904, 110097688710610944, 115877541765447680, 121198880108838912, 126040925748068352, 130382930491998208, 134002974834819072, 136882050645884928, 139177824017711104, 140869276202434560, 141935424881819648, 142355325257777152, 142108071129251840, 141172795974352896, 139528674015707136, 137154921294200832, 134030796723847168, 130135603152945152, 125448688414752768, 119949446372917248, 113617317960613888, 106431792220733440, 98372407329292288, 89418751623036928, 79550464615514112, 68747238008946688, 56988816700866560, 44254999782359040, 30525641532112896, 15780652402081792, 0], 33⟩
def grp0 : List Cell := [cw0, cw1, cw2]
set_option maxRecDepth 100000 in
theorem grp0_mid : groupMid grp0 rowsW = true := by decide +kernel

theorem grp0_ok : groupT grp0 rowsW = true := by
  rw [← groupMid_eq]
  exact grp0_mid
theorem grp0_sound : ∀ cl ∈ grp0, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ :=
  groupT_sound z0c z0s base_cos base_sin rowsW rows_ok grp0 grp0_ok (by
    intro cl hcl
    simp only [grp0, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> (simp only [cw0, cw1, cw2, vz, D]; norm_num))
def allW : List Cell := grp0
set_option maxRecDepth 100000 in
theorem cover_ok : coverOK 163268997291062591488 184467440737095516160 allW = true := by decide +kernel
theorem allW_sound : ∀ cl ∈ allW, ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ ξ : ℝ, 3 ≤ ξ →
    WDG234LC.LemmaCcos m a ξ := by
  intro cl hcl
  simp only [allW, List.mem_append] at hcl
  exact grp0_sound cl hcl

/-- *** LEMMA C on the a-range [36253/4096, 10], every m ≥ 30, ξ ≥ 157/50 (quadrature certificate, kernel-checked) -/
theorem winPart_proof : WinPart (36253 / 4096 : ℝ) (10 : ℝ) := by
  intro m hm a ha1 ha2 ξ hξ
  have h1 : vz 163268997291062591488 ≤ a := by simp only [vz, D]; norm_num; linarith
  have h2 : a ≤ vz 184467440737095516160 := by simp only [vz, D]; norm_num; linarith
  obtain ⟨cl, hcl, hmem⟩ := coverOK_sound allW 163268997291062591488 184467440737095516160 cover_ok a h1 h2
  exact allW_sound cl hcl m hm a hmem ξ (by linarith)

end WDJ234

/-- H4 leaf of Lemma C: large `a` (quadrature on [36253/4096, 10] + wDG's `a ≥ 10`) or low frequencies `0 ≤ ξ ≤ 157/50` (END 1). -/
theorem WDJ234.h4leaf : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ,
    (36253 / 4096 ≤ a ∧ 157 / 50 ≤ ξ) ∨ (0 ≤ ξ ∧ ξ ≤ 157 / 50) → WDG234LC.LemmaCcos m a ξ := by
  intro m hm a ha ξ h
  rcases h with ⟨ha1, hξ⟩ | ⟨hξ0, hξ1⟩
  · rcases le_total a 10 with ha2 | ha2
    · exact WDJ234.winPart_proof m hm a ha1 ha2 ξ hξ
    · exact WDG234LC.lemmaC_large_proof m hm a ha2 ξ hξ
  · exact WDG234LC.lemmaC_end1_proof m hm a ha ξ hξ0 hξ1

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H1_R1_H4_R1.H4 :=
  fun m hm a ha ξ h => WDJ234.h4leaf m hm a ha ξ h
