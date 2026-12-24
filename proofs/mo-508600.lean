import OMAStatements.S_mo_508600
import Mathlib

namespace OMA_H_O
open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_mo_508600.Growth

lemma peak_mono {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ → Ω → E) {s u s' u' : ℝ} (hs : s' ≤ s) (hu : u ≤ u') :
    peak P X s u ≤ peak P X s' u' := by
  unfold peak
  refine le_iInf fun Y => le_iInf fun hY => le_iInf fun h => ?_
  exact iInf_le_of_le Y (iInf_le_of_le hY (iInf_le_of_le
    (fun r hr => h r ⟨hs.trans hr.1, hr.2.trans hu⟩) le_rfl))

lemma up {A B : ℝ≥0∞} {a b a' b' : ℝ} (h : A ≤ ENNReal.ofReal a * B + ENNReal.ofReal b)
    (ha : a ≤ a') (hb : b ≤ b') : A ≤ ENNReal.ofReal a' * B + ENNReal.ofReal b' :=
  h.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl) (ENNReal.ofReal_le_ofReal hb))

lemma lim {A B : ℝ≥0∞} {b : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, A ≤ ENNReal.ofReal (1 + e k) * B + ENNReal.ofReal (b + e k)) :
    A ≤ ENNReal.ofReal 1 * B + ENNReal.ofReal b := by
  have h1 : Tendsto (fun k => ENNReal.ofReal (1 + e k)) atTop (𝓝 (ENNReal.ofReal 1)) := by
    have := he.const_add 1
    rw [add_zero] at this
    exact ENNReal.tendsto_ofReal this
  have h2 : Tendsto (fun k => ENNReal.ofReal (b + e k)) atTop (𝓝 (ENNReal.ofReal b)) := by
    have := he.const_add b
    rw [add_zero] at this
    exact ENNReal.tendsto_ofReal this
  exact ge_of_tendsto' ((ENNReal.Tendsto.mul_const h1 (Or.inl (by simp))).add h2) h

variable {T : ℝ} {D : ℝ → ℝ → Prop} {A : ℝ → ℝ → ℝ≥0∞} {B : ℝ → ℝ≥0∞} {b : ℝ}

lemma fwd (hT : 0 < T) (hb : 0 ≤ b) (R : (ℝ → ℝ) → Prop) (h : Rates T D A B b R) :
    Criterion T D A B b := by
  obtain ⟨α, β, ⟨ca, ma, pa⟩, ⟨cb, mb, pb⟩, a0, b0, hE, _, _⟩ := h
  refine ⟨⟨max (α T) (β T), le_max_of_le_left (pa T), ?_⟩, fun ε hε => ?_⟩
  · intro t δ ht hδ htT hD
    have h1 := ma (show t ≤ T by linarith)
    have h2 := mb (show t ≤ T by linarith)
    refine up (hE t δ ht hδ htT hD) ?_ ?_
    · linarith [le_max_left (α T) (β T)]
    · linarith [le_max_right (α T) (β T)]
  · have h1 := (ca.tendsto 0).eventually (gt_mem_nhds (show α 0 < 1 + ε by linarith))
    have h2 := (cb.tendsto 0).eventually (gt_mem_nhds (show β 0 < b + ε by linarith))
    obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨η / 2, by positivity, ?_⟩
    intro t δ ht hδ htT hD
    have := h3 (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
      linarith [hD.2])
    exact up (hE t δ ht hδ htT hD.1) this.1.le this.2.le

lemma bwd (hb : 0 ≤ b) (h : Criterion T D A B b) :
    Rates T D A B b (fun a => ∃ M : ℝ, ∀ t, a t ≤ M) := by
  classical
  obtain ⟨⟨M, hM, hME⟩, hc⟩ := h
  let e : ℕ → ℝ := fun k => (M + 1) * (1/2) ^ k
  have he : ∀ k, 0 < e k := fun k => by positivity
  have hes : Summable e := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  choose η hη hηE using fun k => hc (e (k+1)) (he _)
  let u : ℕ → ℝ → ℝ := fun k t => e k * min 1 (max t 0 / η k)
  have u0 : ∀ k t, 0 ≤ u k t := fun k t =>
    mul_nonneg (he k).le (le_min zero_le_one (div_nonneg (le_max_right _ _) (hη k).le))
  have u1 : ∀ k t, u k t ≤ e k := fun k t =>
    mul_le_of_le_one_right (he k).le (min_le_left _ _)
  have us : ∀ t, Summable fun k => u k t := fun t =>
    Summable.of_nonneg_of_le (fun k => u0 k t) (fun k => u1 k t) hes
  let φ : ℝ → ℝ := fun t => ∑' k, u k t
  have p0 : ∀ t, 0 ≤ φ t := fun t => tsum_nonneg fun k => u0 k t
  have p1 : ∀ t, φ t ≤ ∑' k, e k := fun t => (us t).tsum_le_tsum (fun k => u1 k t) hes
  have pc : Continuous φ := by
    refine continuous_tsum (fun k => ?_) hes (fun k t => ?_)
    · exact continuous_const.mul (continuous_const.min ((continuous_id.max continuous_const).div_const _))
    · rw [Real.norm_eq_abs, abs_of_nonneg (u0 k t)]; exact u1 k t
  have pm : Monotone φ := by
    intro s t hst
    refine (us s).tsum_le_tsum (fun k => ?_) (us t)
    refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (he k).le
    exact div_le_div_of_nonneg_right (max_le_max hst le_rfl) (hη k).le
  have pz : φ 0 = 0 := by
    have : ∀ k, u k 0 = 0 := fun k => by simp [u]
    show ∑' k, u k 0 = 0
    simp only [this, tsum_zero]
  have hreg : ∀ c : ℝ, 0 ≤ c → Regular (fun t => c + φ t) := fun c hc =>
    ⟨continuous_const.add pc, fun s t h => by simpa using pm h, fun t => add_nonneg hc (p0 t)⟩
  refine ⟨fun t => 1 + φ t, fun t => b + φ t, hreg 1 zero_le_one, hreg b hb, by simp [pz],
    by simp [pz], ?_, ⟨1 + ∑' k, e k, fun t => by linarith [p1 t]⟩,
    ⟨b + ∑' k, e k, fun t => by linarith [p1 t]⟩⟩
  intro t δ ht hδ htT hD
  have hE0 : A t (t + δ) ≤ ENNReal.ofReal (1 + e 0) * B t + ENNReal.ofReal (b + e 0) := by
    refine up (hME t δ ht hδ htT hD) ?_ ?_ <;> simp [e]
  by_cases hk : ∃ k, η k < t
  · have h1 := Nat.find_spec hk
    have h2 := fun m => Nat.find_min (H := hk) (m := m)
    set k := Nat.find hk with hkd
    have h3 : e k ≤ φ t := by
      have h4 : u k t = e k := by
        show e k * min 1 (max t 0 / η k) = e k
        rw [max_eq_left ht, min_eq_left, mul_one]
        rw [le_div_iff₀ (hη k)]; linarith
      rw [← h4]
      exact (us t).le_tsum k (fun j _ => u0 j t)
    have h5 : A t (t + δ) ≤ ENNReal.ofReal (1 + e k) * B t + ENNReal.ofReal (b + e k) := by
      rcases Nat.eq_zero_or_eq_succ_pred k with h0 | h0
      · rw [h0]; exact hE0
      · have h6 := h2 k.pred (by omega)
        rw [h0]
        exact hηE k.pred t δ ht hδ htT ⟨hD, not_lt.mp h6⟩
    exact up h5 (by linarith) (by linarith)
  · push Not at hk
    have hl : Tendsto (fun k => e (k+1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hes.tendsto_atTop_zero
    have := lim (A := A t (t + δ)) (B := B t) (b := b) hl
      (fun k => hηE k t δ ht hδ htT ⟨hD, hk k⟩)
    exact up this (by linarith [p0 t]) (by linarith [p0 t])

lemma weaken {R R' : (ℝ → ℝ) → Prop} (hR : ∀ a, R a → R' a) (h : Rates T D A B b R) :
    Rates T D A B b R' := by
  obtain ⟨α, β, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨α, β, h1, h2, h3, h4, h5, hR _ h6, hR _ h7⟩

end OMA_H_O

open OMA_H_O OMA.S_mo_508600.Growth in
theorem OMA.solution : type_of% @OMA.S_mo_508600.main := by
  intro Ω E _ _ P _ X T hT D B b hb
  refine ⟨⟨fwd hT hb _, fun h => weaken (fun _ _ => trivial) (bwd hb h)⟩,
    ⟨fwd hT hb _, fun h => weaken ?_ (bwd hb h)⟩, ⟨fwd hT hb _, bwd hb⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro a ⟨M, hM⟩ ε hε
    refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
    have h1 : 1 ≤ Real.exp (ε * t) := Real.one_le_exp (by positivity)
    calc a t ≤ max M 0 := (hM t).trans (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_right (le_max_right _ _) h1
  · rintro ⟨α, β, _, _, _, _, hE, C, hC, h⟩
    exact ⟨C, hC, fun t δ ht hδ htT hD => up (hE t δ ht hδ htT hD) (h t ht).1 (h t ht).2⟩
  · rintro ⟨C, hC, hE⟩
    have hreg : ∀ c : ℝ, 0 ≤ c → Regular (fun t => c + C * max t 0) := fun c hc =>
      ⟨by fun_prop, fun s t h => by
        have : max s 0 ≤ max t 0 := max_le_max h le_rfl
        show c + C * max s 0 ≤ c + C * max t 0
        gcongr, fun t => add_nonneg hc (mul_nonneg hC (le_max_right _ _))⟩
    refine ⟨_, _, hreg 1 zero_le_one, hreg b hb, by simp, by simp, ?_, C, hC, fun t ht => ?_⟩
    · intro t δ ht hδ htT hD
      have := hE t δ ht hδ htT hD
      simpa only [max_eq_left ht] using this
    · simp only [max_eq_left ht]
      exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨α, β, _, _, a0, b0, hE, _⟩
    have := hE 0 T le_rfl hT.le (by simp) trivial
    simpa [a0, b0] using this
  · intro h
    refine ⟨fun _ => 1, fun _ => b, ⟨continuous_const, monotone_const, fun _ => zero_le_one⟩,
      ⟨continuous_const, monotone_const, fun _ => hb⟩, rfl, rfl, ?_, trivial, trivial⟩
    intro t δ ht hδ htT _
    rw [ENNReal.ofReal_one, one_mul]
    exact (peak_mono P X ht htT).trans (h.trans (add_le_add (peak_mono P X le_rfl ht) le_rfl))
