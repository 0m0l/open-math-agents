import OMAStatements.S_mo_37380
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Metrizable.Basic

open OMA.S_mo_37380
universe u
open Set Filter Topology

namespace OMA.P_mo_37380

noncomputable def sg (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem sg_norm (z : ℂ) : ‖sg z‖ = ‖z‖ := by
  simp [sg, Complex.norm_def, Complex.normSq_apply]

theorem sg_cont : Continuous sg := by
  have : sg = fun z : ℂ => ((z.re : ℝ) : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [sg]
  rw [this]
  fun_prop

theorem sg_smul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : sg ((c : ℂ) * z) = c * sg z := by
  apply Complex.ext <;> simp [sg, abs_mul, abs_of_nonneg hc]

noncomputable def Om : ℕ → ℂ → ℂ
  | 0, z => (‖z‖ : ℂ)
  | _ + 1, z => sg z ^ 2 / (‖z‖ : ℂ)

theorem Om_norm (n : ℕ) (z : ℂ) : ‖Om n z‖ = ‖z‖ := by
  cases n with
  | zero => simp [Om]
  | succ n =>
    simp only [Om, norm_div, norm_pow, sg_norm, Complex.norm_real, norm_norm]
    by_cases h : ‖z‖ = 0
    · simp [h]
    · field_simp

theorem Om_zero (n : ℕ) : Om n 0 = 0 := by
  rw [← norm_eq_zero, Om_norm, norm_zero]

theorem Om_smul (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : Om n ((c : ℂ) * z) = c * Om n z := by
  cases n with
  | zero => simp [Om, abs_of_nonneg hc]
  | succ n =>
    simp only [Om, sg_smul hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      Complex.ofReal_mul]
    by_cases h : z = 0
    · subst h; simp
    by_cases h2 : c = 0
    · subst h2; simp
    have h' : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    have h2' : (c : ℂ) ≠ 0 := by simpa using h2
    field_simp

theorem Om_cont (n : ℕ) : Continuous (Om n) := by
  cases n with
  | zero => exact Complex.continuous_ofReal.comp continuous_norm
  | succ n =>
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z = 0
    · subst h
      rw [ContinuousAt, Om_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp only [Om_norm]
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · have h' : (‖z‖ : ℂ) ≠ 0 := by simpa using h
      exact (sg_cont.continuousAt.pow 2).div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt h'

def Good (n : ℕ) (v d : ℂ) : Prop :=
  ‖v‖ ≤ 1 ∧ ‖d‖ = 1 ∧ (‖v‖ : ℂ) * d = Om n v ∧ (n = 0 → d = 1)

noncomputable def pr (n : ℕ) (u v : ℂ) : ℕ → ℂ :=
  fun j => if j = n then u else if j = n + 1 then v else 0

theorem pr_a (n : ℕ) (u v : ℂ) : pr n u v n = u := by simp [pr]
theorem pr_b (n : ℕ) (u v : ℂ) : pr n u v (n + 1) = v := by simp [pr]
theorem pr_c {n j : ℕ} (u v : ℂ) (h1 : j ≠ n) (h2 : j ≠ n + 1) : pr n u v j = 0 := by
  simp [pr, h1, h2]
theorem pr_shift (n : ℕ) (v : ℂ) : pr n 0 v = pr (n + 1) v 0 := by
  funext j
  by_cases h1 : j = n
  · subst h1; simp [pr]
  · by_cases h2 : j = n + 1 <;> simp [pr, h1, h2]

theorem pr_cont {Y : Type*} [TopologicalSpace Y] (n : ℕ) {u v : Y → ℂ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun y => pr n (u y) (v y) := by
  apply continuous_pi
  intro j
  simp only [pr]
  split_ifs
  · exact hu
  · exact hv
  · exact continuous_const

def K (n : ℕ) : Set (ℕ → ℂ) :=
  {z | ∃ v d, Good n v d ∧ z = pr n (((1 - ‖v‖ : ℝ) : ℂ) * d) v}

def XX : Set (ℕ → ℂ) := {z | z = 0 ∨ ∃ n, z ∈ K n}

theorem K_compact (n : ℕ) : IsCompact (K n) := by
  have hc : IsClosed {p : ℂ × ℂ | Good n p.1 p.2} := by
    have h1 : IsClosed {p : ℂ × ℂ | ‖p.1‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℂ × ℂ | ‖p.2‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
    have h3 : IsClosed {p : ℂ × ℂ | (‖p.1‖ : ℂ) * p.2 = Om n p.1} :=
      isClosed_eq (by fun_prop) ((Om_cont n).comp continuous_fst)
    have h4 : IsClosed {p : ℂ × ℂ | n = 0 → p.2 = 1} := by
      by_cases h : n = 0
      · simp only [h, true_imp_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
      · simp [h]
    exact h1.inter (h2.inter (h3.inter h4))
  have hk : IsCompact {p : ℂ × ℂ | Good n p.1 p.2} := by
    refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      hc ?_
    rintro ⟨v, d⟩ h
    exact ⟨by simpa using h.1, by simpa using h.2.1.le⟩
  have := hk.image (f := fun p : ℂ × ℂ => pr n (((1 - ‖p.1‖ : ℝ) : ℂ) * p.2) p.1)
    (pr_cont n (by fun_prop) (by fun_prop))
  convert this using 1
  ext z
  constructor
  · rintro ⟨v, d, h, rfl⟩; exact ⟨(v, d), h, rfl⟩
  · rintro ⟨⟨v, d⟩, h, rfl⟩; exact ⟨v, d, h, rfl⟩

theorem XX_compact : IsCompact XX := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf
  by_cases h : ∃ n, K n ∈ f
  · obtain ⟨n, hn⟩ := h
    obtain ⟨x, hx, hl⟩ := (K_compact n).ultrafilter_le_nhds f (le_principal_iff.2 hn)
    exact ⟨x, Or.inr ⟨n, hx⟩, hl⟩
  · push Not at h
    refine ⟨0, Or.inl rfl, ?_⟩
    rw [nhds_pi, Filter.le_pi]
    intro j
    have h1 : ∀ᶠ z in (f : Filter (ℕ → ℂ)), ∀ n ∈ Set.Iio (j + 1), z ∉ K n :=
      (Filter.eventually_all_finite (Set.finite_Iio (j + 1))).2 fun n _ =>
        Ultrafilter.compl_mem_iff_notMem.2 (h n)
    have h2 : ∀ᶠ z in (f : Filter (ℕ → ℂ)), z ∈ XX := le_principal_iff.1 hf
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [h1, h2] with z hz hX
    rcases hX with rfl | ⟨n, hn⟩
    · rfl
    · have : ¬ n < j + 1 := fun hh => hz n hh hn
      obtain ⟨v, d, -, rfl⟩ := hn
      exact (pr_c _ _ (by omega) (by omega)).symm

noncomputable def Hf (z : ℕ → ℂ) : ℝ := ∑' j, (1 / 2 : ℝ) ^ j * min ‖z j‖ 1

theorem Hf_cont : Continuous Hf := by
  refine continuous_tsum (u := fun j => (1 / 2 : ℝ) ^ j) (fun j => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  · fun_prop
  · intro j z
    have h1 : 0 ≤ min ‖z j‖ 1 := le_min (norm_nonneg _) zero_le_one
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)

theorem Hf_zero : Hf 0 = 0 := by simp [Hf]

theorem Hf_pr (n : ℕ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Hf (pr n u v) = (1 / 2 : ℝ) ^ n * ‖u‖ + (1 / 2 : ℝ) ^ (n + 1) * ‖v‖ := by
  rw [Hf, tsum_eq_sum (s := {n, n + 1})]
  · rw [Finset.sum_pair (by omega), pr_a, pr_b, min_eq_left hu, min_eq_left hv]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [pr_c _ _ hj.1 hj.2]; simp

theorem Hf_K {n : ℕ} {v d : ℂ} (h : Good n v d) :
    Hf (pr n (((1 - ‖v‖ : ℝ) : ℂ) * d) v) = (1 / 2 : ℝ) ^ n * (1 - ‖v‖ / 2) := by
  have h1 : ‖((1 - ‖v‖ : ℝ) : ℂ) * d‖ = 1 - ‖v‖ := by
    rw [norm_mul, h.2.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [h.1])]
  rw [Hf_pr n (by rw [h1]; linarith [norm_nonneg v]) h.1, h1]
  ring

theorem pw_le {m n : ℕ} : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n ↔ n ≤ m :=
  pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

theorem slab {z : ℕ → ℂ} (hz : z ∈ XX) {n : ℕ} (h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ Hf z)
    (h2 : Hf z ≤ (1 / 2 : ℝ) ^ n) : z ∈ K n := by
  rcases hz with rfl | ⟨k, v, d, hg, rfl⟩
  · rw [Hf_zero] at h1
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  · rw [Hf_K hg] at h1 h2
    have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hs := hg.1
    have hs0 := norm_nonneg v
    rcases lt_trichotomy k n with h | h | h
    · have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (k + 1) := pw_le.2 h
      have h4 : ‖v‖ = 1 := by
        rw [pow_succ] at h3
        nlinarith
      have h5 : n ≤ k + 1 := by
        apply pw_le.1
        refine le_trans ?_ h2
        rw [h4, pow_succ]; linarith
      obtain rfl : n = k + 1 := by omega
      refine ⟨0, v, ⟨by simp, h4, by simp [Om_zero], by omega⟩, ?_⟩
      rw [h4]; simp [pr_shift]
    · subst h; exact ⟨v, d, hg, rfl⟩
    · have h3 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) := pw_le.2 h
      have h4 : ‖v‖ = 0 := by nlinarith
      have h5 : k ≤ n + 1 := by
        apply pw_le.1
        refine le_trans h1 ?_
        rw [h4]; simp
      obtain rfl : k = n + 1 := by omega
      have h6 : v = 0 := norm_eq_zero.1 h4
      subst h6
      refine ⟨d, Om n d, ⟨hg.2.1.le, by rw [Om_norm, hg.2.1], by rw [hg.2.1]; simp, ?_⟩, ?_⟩
      · rintro rfl; simp [Om, hg.2.1]
      · rw [hg.2.1]; simp [pr_shift]

theorem level {z : ℕ → ℂ} (hz : z ∈ XX) {n : ℕ} (h1 : Hf z = (1 / 2 : ℝ) ^ (n + 1)) :
    ∃ w, ‖w‖ = 1 ∧ z = pr (n + 1) w 0 := by
  obtain ⟨v, d, hg, rfl⟩ := slab hz (n := n) h1.ge (by rw [h1]; exact pw_le.2 (by omega))
  rw [Hf_K hg, pow_succ] at h1
  have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have h4 : ‖v‖ = 1 := by nlinarith
  refine ⟨v, h4, ?_⟩
  rw [h4]; simp [pr_shift]

theorem Hf_le_one {z : ℕ → ℂ} (hz : z ∈ XX) : 0 ≤ Hf z ∧ Hf z ≤ 1 := by
  rcases hz with rfl | ⟨k, v, d, hg, rfl⟩
  · rw [Hf_zero]; norm_num
  · rw [Hf_K hg]
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := hg.1
    have := norm_nonneg v
    constructor
    · apply mul_nonneg h1.le; linarith
    · nlinarith

theorem Hf_eq_zero {z : ℕ → ℂ} (hz : z ∈ XX) (h : Hf z = 0) : z = 0 := by
  rcases hz with rfl | ⟨k, v, d, hg, rfl⟩
  · rfl
  · rw [Hf_K hg] at h
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have := hg.1
    nlinarith

theorem XX_norm {z : ℕ → ℂ} (hz : z ∈ XX) (j : ℕ) : ‖z j‖ ≤ 1 := by
  rcases hz with rfl | ⟨k, v, d, hg, rfl⟩
  · simp
  · simp only [pr]
    split_ifs
    · rw [norm_mul, hg.2.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hg.1])]
      linarith [norm_nonneg v]
    · exact hg.1
    · simp

/-! ### The cone maps -/

theorem cone_maps (n : ℕ) : ∃ ze ed : ℂ → ℂ, Continuous ze ∧ Continuous ed ∧
    (∀ v, ‖v‖ ≤ 1 → Good n (ze v) (ed v)) ∧ (∀ v, ‖v‖ = 1 → ze v = v) ∧
    (n = 0 → ∀ v, ze v = v) := by
  cases n with
  | zero =>
    exact ⟨id, fun _ => 1, continuous_id, continuous_const,
      fun v hv => ⟨hv, by simp, by simp [Om], fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n =>
    let c : ℂ → ℝ := fun v => 2 * max 0 (‖v‖ - 1 / 2) / max ‖v‖ (1 / 2)
    let E : ℂ → ℂ := fun v => sg v + ((max 0 (1 / 2 - ‖v‖) : ℝ) : ℂ) * Complex.I
    have hE : ∀ v, E v ≠ 0 := by
      intro v h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp [E, sg] at hre him
      have h1 := abs_nonneg v.im
      have h2 : 0 ≤ max 0 (2⁻¹ - ‖v‖) := le_max_left _ _
      have h3 : |v.im| = 0 := by linarith
      have h4 : v = 0 := Complex.ext hre (abs_eq_zero.1 h3)
      subst h4
      norm_num at him
    have hEc : Continuous E := sg_cont.add (by fun_prop)
    have hcc : Continuous c := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun v => ?_
      have : (0 : ℝ) < max ‖v‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
      exact this.ne'
    refine ⟨fun v => (c v : ℂ) * v, fun v => E v ^ 2 / (‖E v‖ : ℂ) ^ 2, by fun_prop,
      Continuous.div (by fun_prop) (by fun_prop) (fun v => by simpa using hE v), ?_, ?_, by simp⟩
    · intro v hv
      have hc0 : 0 ≤ c v := by
        apply div_nonneg
        · exact mul_nonneg zero_le_two (le_max_left _ _)
        · exact le_max_of_le_left (norm_nonneg _)
      have hn : ‖(c v : ℂ) * v‖ = c v * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      have hd : ‖E v ^ 2 / (‖E v‖ : ℂ) ^ 2‖ = 1 := by
        have : ‖E v‖ ≠ 0 := by simpa using hE v
        simp [this]
      rcases le_or_gt ‖v‖ (1 / 2) with h | h
      · have : c v = 0 := by simp only [c]; rw [max_eq_left (by linarith)]; simp
        refine ⟨by rw [hn, this]; simp, hd, by simp only []; rw [this]; simp [Om_zero], by simp⟩
      · have hv0 : (0 : ℝ) < ‖v‖ := by linarith
        have h1 : c v = 2 * (‖v‖ - 1 / 2) / ‖v‖ := by
          simp only [c]; rw [max_eq_right (by linarith), max_eq_left h.le]
        have h2 : E v = sg v := by
          simp only [E]; rw [max_eq_left (by linarith)]; simp
        refine ⟨?_, hd, ?_, by simp⟩
        · rw [hn, h1, div_mul_cancel₀ _ hv0.ne']; linarith
        · simp only []
          rw [Om_smul _ hc0, hn, h2, sg_norm]
          have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
          simp only [Om, Complex.ofReal_mul]
          field_simp
    · intro v hv
      have : c v = 1 := by simp only [c]; rw [hv]; norm_num
      simp [this]

noncomputable def ze (n : ℕ) : ℂ → ℂ := (cone_maps n).choose
noncomputable def ed (n : ℕ) : ℂ → ℂ := (cone_maps n).choose_spec.choose
theorem ze_cont (n : ℕ) : Continuous (ze n) := (cone_maps n).choose_spec.choose_spec.1
theorem ed_cont (n : ℕ) : Continuous (ed n) := (cone_maps n).choose_spec.choose_spec.2.1
theorem zed_good (n : ℕ) : ∀ v, ‖v‖ ≤ 1 → Good n (ze n v) (ed n v) :=
  (cone_maps n).choose_spec.choose_spec.2.2.1
theorem ze_one (n : ℕ) : ∀ v, ‖v‖ = 1 → ze n v = v :=
  (cone_maps n).choose_spec.choose_spec.2.2.2.1
theorem ze_zero : ∀ v, ze 0 v = v := (cone_maps 0).choose_spec.choose_spec.2.2.2.2 rfl

theorem ed_one (n : ℕ) {v : ℂ} (hv : ‖v‖ = 1) : ed n v = Om n v := by
  have := (zed_good n v hv.le).2.2.1
  rwa [ze_one n v hv, hv, Complex.ofReal_one, one_mul] at this

noncomputable def q (n : ℕ) (v : ℂ) : ℕ → ℂ :=
  pr n (((1 - ‖ze n v‖ : ℝ) : ℂ) * ed n v) (ze n v)

theorem q_mem (n : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1) : q n v ∈ XX :=
  Or.inr ⟨n, _, _, zed_good n v hv, rfl⟩

theorem q_cont (n : ℕ) : Continuous (q n) := by
  have h1 := ze_cont n
  have h2 := ed_cont n
  exact pr_cont n (by fun_prop) h1

/-! ### Extension lemmas -/

section ext
variable {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]

theorem tz {B : Set Y} (hB : IsClosed B) {g : Y → ℂ} (hg : ContinuousOn g B)
    (h1 : ∀ y ∈ B, ‖g y‖ ≤ 1) :
    ∃ G : Y → ℂ, Continuous G ∧ (∀ y, ‖G y‖ ≤ 1) ∧ ∀ y ∈ B, G y = g y := by
  obtain ⟨G0, h⟩ := ContinuousMap.exists_restrict_eq hB (⟨B.restrict g, hg.restrict⟩ : C(B, ℂ))
  have hG : ∀ y ∈ B, G0 y = g y := fun y hy => congrArg (fun f : C(B, ℂ) => f ⟨y, hy⟩) h
  have hp : ∀ y, (0 : ℝ) < max 1 ‖G0 y‖ := fun y => lt_max_of_lt_left one_pos
  refine ⟨fun y => (((max 1 ‖G0 y‖)⁻¹ : ℝ) : ℂ) * G0 y, ?_, ?_, ?_⟩
  · have : Continuous fun y => (max 1 ‖G0 y‖)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun y => (hp y).ne'
    fun_prop
  · intro y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hp y).le),
      inv_mul_le_iff₀ (hp y), mul_one]
    exact le_max_right _ _
  · intro y hy
    simp only []
    rw [hG y hy, max_eq_left (h1 y hy)]; simp

theorem cyl_ext (n : ℕ) {B : Set Y} (hB : IsClosed B) {z d : Y → ℂ} (hz : ContinuousOn z B)
    (hd : ContinuousOn d B) (h1 : ∀ y ∈ B, ‖z y‖ ≤ 1) (h2 : ∀ y ∈ B, ‖d y‖ ≤ 1)
    (h3 : ∀ y ∈ B, (‖z y‖ : ℂ) * d y = Om n (z y)) :
    ∃ z' d' : Y → ℂ, Continuous z' ∧ Continuous d' ∧ (∀ y, ‖z' y‖ ≤ 1) ∧ (∀ y, ‖d' y‖ ≤ 1) ∧
      (∀ y, (‖z' y‖ : ℂ) * d' y = Om n (z' y)) ∧ (∀ y ∈ B, z' y = z y) ∧ ∀ y ∈ B, d' y = d y := by
  obtain ⟨Z, hZc, hZ1, hZB⟩ := tz hB hz h1
  obtain ⟨D, hDc, hD1, hDB⟩ := tz hB hd h2
  have hOc := (Om_cont n).comp hZc
  let W : Y → ℝ := fun y => ‖Om n (Z y) - (‖Z y‖ : ℂ) * D y‖
  have hWc : Continuous W := (hOc.sub (by fun_prop)).norm
  have hW0 : ∀ y, 0 ≤ W y := fun y => norm_nonneg _
  have hWB : ∀ y ∈ B, W y = 0 := by
    intro y hy
    simp only [W]; rw [hZB y hy, hDB y hy, h3 y hy]; simp
  let c : Y → ℝ := fun y => max 0 (1 - W y / ‖Z y‖ ^ 2)
  have hc0 : ∀ y, 0 ≤ c y := fun y => le_max_left _ _
  have hc1 : ∀ y, c y ≤ 1 := fun y => max_le zero_le_one
    (by have : 0 ≤ W y / ‖Z y‖ ^ 2 := div_nonneg (hW0 y) (by positivity)
        linarith)
  let E : Set Y := {y | W y ≤ ‖Z y‖ ^ 2}
  have hE : IsClosed E := isClosed_le hWc (by fun_prop)
  have hBE : B ⊆ E := fun y hy => by
    change W y ≤ _; rw [hWB y hy]; positivity
  classical
  let d1 : Y → ℂ := fun y => if Z y = 0 then D y else Om n (Z y) / (‖Z y‖ : ℂ)
  have hd1n : ∀ y, ‖d1 y‖ ≤ 1 := by
    intro y
    simp only [d1]
    split_ifs with h
    · exact hD1 y
    · have : ‖Z y‖ ≠ 0 := by simpa using h
      simp [Om_norm, this]
  have hd1c : ContinuousOn d1 E := by
    intro y hy
    by_cases h : Z y = 0
    · have hb : ∀ y' ∈ E, ‖d1 y' - D y'‖ ≤ ‖Z y'‖ := by
        intro y' hy'
        simp only [d1]
        split_ifs with h'
        · simp
        · have h0 : 0 < ‖Z y'‖ := by simpa using h'
          have h0' : (‖Z y'‖ : ℂ) ≠ 0 := by simpa using h'
          have : Om n (Z y') / (‖Z y'‖ : ℂ) - D y' =
              (Om n (Z y') - (‖Z y'‖ : ℂ) * D y') / (‖Z y'‖ : ℂ) := by field_simp
          rw [this, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ h0]
          have : W y' ≤ ‖Z y'‖ ^ 2 := hy'
          simpa [W, sq] using this
      have h5 : Tendsto (fun y' => d1 y' - D y') (𝓝[E] y) (𝓝 0) := by
        refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hb) ?_
        have := (hZc.norm.tendsto y).mono_left (nhdsWithin_le_nhds (s := E))
        simpa [h] using this
      have h6 := h5.add ((hDc.tendsto y).mono_left (nhdsWithin_le_nhds (s := E)))
      have h7 : d1 y = 0 + D y := by simp [d1, h]
      rw [ContinuousWithinAt, h7]
      simpa using h6
    · have h0' : (‖Z y‖ : ℂ) ≠ 0 := by simpa using h
      have : ContinuousAt (fun y => Om n (Z y) / (‖Z y‖ : ℂ)) y :=
        hOc.continuousAt.div (by fun_prop) h0'
      refine (this.congr ?_).continuousWithinAt
      filter_upwards [hZc.continuousAt.eventually_ne h] with y' hy'
      simp [d1, hy']
  obtain ⟨d', hd'c, hd'1, hd'E⟩ := tz hE hd1c (fun y _ => hd1n y)
  refine ⟨fun y => (c y : ℂ) * Z y, d', ?_, hd'c, ?_, hd'1, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases h : Z y = 0
    · rw [ContinuousAt, h, mul_zero]
      refine squeeze_zero_norm (a := fun y => ‖Z y‖) (fun y => ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 y)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc1 y)
      · simpa [h] using hZc.norm.tendsto y
    · have h0 : ‖Z y‖ ^ 2 ≠ 0 := by simpa using h
      have : ContinuousAt c y :=
        continuousAt_const.max (continuousAt_const.sub (hWc.continuousAt.div (by fun_prop) h0))
      exact (Complex.continuous_ofReal.continuousAt.comp this).mul hZc.continuousAt
  · intro y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 y)]
    exact mul_le_one₀ (hc1 y) (norm_nonneg _) (hZ1 y)
  · intro y
    simp only []
    rw [Om_smul n (hc0 y), norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 y)]
    by_cases hcy : c y = 0
    · simp [hcy]
    by_cases h : Z y = 0
    · simp [h, Om_zero]
    have h0 : 0 < ‖Z y‖ ^ 2 := by have : 0 < ‖Z y‖ := by simpa using h
                                  positivity
    have h0' : (‖Z y‖ : ℂ) ≠ 0 := by simpa using h
    have hyE : y ∈ E := by
      by_contra hn
      have hn' : ‖Z y‖ ^ 2 < W y := not_le.1 hn
      apply hcy
      have : 1 ≤ W y / ‖Z y‖ ^ 2 := (one_le_div h0).2 hn'.le
      exact max_eq_left (by linarith)
    rw [hd'E y hyE]
    simp only [d1, h, if_false, Complex.ofReal_mul]
    field_simp
  · intro y hy
    simp only [c]
    rw [hWB y hy, hZB y hy]; simp
  · intro y hy
    rw [hd'E y (hBE hy)]
    simp only [d1]
    split_ifs with h
    · exact hDB y hy
    · have h0' : (‖Z y‖ : ℂ) ≠ 0 := by simpa using h
      rw [div_eq_iff h0', hZB y hy, ← h3 y hy, mul_comm]

/-- One slab. -/
theorem slab_map {A : Set Y} (hA : IsClosed A) {f : Y → ℕ → ℂ} (hfX : ∀ y ∈ A, f y ∈ XX)
    {p : ℕ → Y → ℂ} (hpc : ∀ j, Continuous (p j)) (hp1 : ∀ j y, ‖p j y‖ ≤ 1)
    (hpA : ∀ j, ∀ y ∈ A, p j y = f y j) {h : Y → ℝ} (hc : Continuous h)
    (hhA : ∀ y ∈ A, h y = Hf (f y)) (n : ℕ) :
    ∃ R : Y → ℕ → ℂ, Continuous R ∧ (∀ y, R y ∈ XX) ∧
      (∀ y ∈ A, (1 / 2 : ℝ) ^ (n + 1) ≤ h y → h y ≤ (1 / 2 : ℝ) ^ n → R y = f y) ∧
      (∀ y, h y = (1 / 2 : ℝ) ^ (n + 1) → R y = q n (p (n + 1) y)) ∧
      (∀ k, n = k + 1 → ∀ y, h y = (1 / 2 : ℝ) ^ n → R y = q k (p n y)) ∧
      ∀ y j, j + 1 < n → R y j = 0 := by
  cases n with
  | zero =>
    refine ⟨fun y => q 0 (p 1 y), (q_cont 0).comp (hpc 1), fun y => q_mem 0 (hp1 1 y), ?_,
      fun y _ => rfl, by omega, by omega⟩
    intro y hy h1 h2
    rw [hhA y hy] at h1 h2
    obtain ⟨v, d, hg, he⟩ := slab (hfX y hy) h1 h2
    have h3 : p 1 y = v := by rw [hpA 1 y hy, he]; exact pr_b 0 _ _
    have h4 := (zed_good 0 v hg.1).2.2.2 rfl
    simp only [q]
    rw [h3, he, ze_zero, h4, hg.2.2.2 rfl]
  | succ k =>
    classical
    let S1 : Set Y := {y | h y = (1 / 2 : ℝ) ^ (k + 2)}
    let S2 : Set Y := {y | h y = (1 / 2 : ℝ) ^ (k + 1)}
    let S3 : Set Y := A ∩ {y | (1 / 2 : ℝ) ^ (k + 2) ≤ h y ∧ h y ≤ (1 / 2 : ℝ) ^ (k + 1)}
    have hS1 : IsClosed S1 := isClosed_eq hc continuous_const
    have hS2 : IsClosed S2 := isClosed_eq hc continuous_const
    have hS3 : IsClosed S3 := hA.inter
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
    let z : Y → ℂ := fun y => if h y = (1 / 2 : ℝ) ^ (k + 2) then ze (k + 1) (p (k + 2) y)
      else if h y = (1 / 2 : ℝ) ^ (k + 1) then 0 else p (k + 2) y
    let d : Y → ℂ := fun y => if h y = (1 / 2 : ℝ) ^ (k + 2) then ed (k + 1) (p (k + 2) y)
      else if h y = (1 / 2 : ℝ) ^ (k + 1) then p (k + 1) y
      else p (k + 1) y + Om (k + 1) (p (k + 2) y)
    have hpne : (1 / 2 : ℝ) ^ (k + 1) ≠ (1 / 2 : ℝ) ^ (k + 2) := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      rw [pow_succ _ (k + 1)]; linarith
    have hz1 : ∀ y ∈ S1, z y = ze (k + 1) (p (k + 2) y) := fun y hy => if_pos hy
    have hd1 : ∀ y ∈ S1, d y = ed (k + 1) (p (k + 2) y) := fun y hy => if_pos hy
    have hz2 : ∀ y ∈ S2, z y = 0 := by
      intro y hy
      have hy' : h y = (1 / 2 : ℝ) ^ (k + 1) := hy
      simp only [z]; rw [hy', if_neg hpne, if_pos rfl]
    have hd2 : ∀ y ∈ S2, d y = p (k + 1) y := by
      intro y hy
      have hy' : h y = (1 / 2 : ℝ) ^ (k + 1) := hy
      simp only [d]; rw [hy', if_neg hpne, if_pos rfl]
    have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h3 : ∀ y ∈ S3, ∃ v e, Good (k + 1) v e ∧
        f y = pr (k + 1) (((1 - ‖v‖ : ℝ) : ℂ) * e) v ∧ z y = v ∧ d y = e ∧
        z y = p (k + 2) y ∧ d y = p (k + 1) y + Om (k + 1) (p (k + 2) y) := by
      rintro y ⟨hyA, hy1, hy2⟩
      rw [hhA y hyA] at hy1 hy2
      obtain ⟨v, e, hg, he⟩ := slab (hfX y hyA) hy1 hy2
      have e1 : p (k + 2) y = v := by rw [hpA _ y hyA, he]; exact pr_b _ _ _
      have e2 : p (k + 1) y = ((1 - ‖v‖ : ℝ) : ℂ) * e := by rw [hpA _ y hyA, he]; exact pr_a _ _ _
      have e3 : p (k + 1) y + Om (k + 1) (p (k + 2) y) = e := by
        rw [e1, e2, ← hg.2.2.1]; push_cast; ring
      have e4 : h y = (1 / 2 : ℝ) ^ (k + 1) * (1 - ‖v‖ / 2) := by rw [hhA y hyA, he, Hf_K hg]
      have e5 : z y = v ∧ d y = e := by
        by_cases c1 : h y = (1 / 2 : ℝ) ^ (k + 2)
        · have hv : ‖v‖ = 1 := by
            rw [e4, pow_succ _ (k + 1)] at c1
            nlinarith
          rw [hz1 y c1, hd1 y c1, e1, ze_one _ v hv, ed_one _ hv, ← hg.2.2.1, hv]
          simp
        · by_cases c2 : h y = (1 / 2 : ℝ) ^ (k + 1)
          · have hv : ‖v‖ = 0 := by rw [e4] at c2; nlinarith
            rw [hz2 y c2, hd2 y c2, e2, hv]
            simp [(norm_eq_zero.1 hv)]
          · simp only [z, d]
            rw [if_neg c1, if_neg c2, if_neg c1, if_neg c2]
            exact ⟨e1, e3⟩
      exact ⟨v, e, hg, he, e5.1, e5.2, e5.1.trans e1.symm, e5.2.trans e3.symm⟩
    have hzc : ContinuousOn z (S1 ∪ S2 ∪ S3) := by
      refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2) ?_
        (hS1.union hS2) hS3
      · exact ((ze_cont _).comp (hpc _)).continuousOn.congr hz1
      · exact (continuousOn_const (c := (0 : ℂ))).congr hz2
      · exact (hpc (k + 2)).continuousOn.congr fun y hy => by
          obtain ⟨_, _, _, _, _, _, h, _⟩ := h3 y hy; exact h
    have hdc : ContinuousOn d (S1 ∪ S2 ∪ S3) := by
      refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2) ?_
        (hS1.union hS2) hS3
      · exact ((ed_cont _).comp (hpc _)).continuousOn.congr hd1
      · exact (hpc (k + 1)).continuousOn.congr hd2
      · exact ((hpc (k + 1)).add ((Om_cont (k + 1)).comp (hpc (k + 2)))).continuousOn.congr
          fun y hy => by obtain ⟨_, _, _, _, _, _, _, h⟩ := h3 y hy; exact h
    have hall : ∀ y ∈ S1 ∪ S2 ∪ S3, ‖z y‖ ≤ 1 ∧ ‖d y‖ ≤ 1 ∧
        (‖z y‖ : ℂ) * d y = Om (k + 1) (z y) := by
      rintro y ((hy | hy) | hy)
      · have := zed_good (k + 1) _ (hp1 (k + 2) y)
        rw [hz1 y hy, hd1 y hy]; exact ⟨this.1, this.2.1.le, this.2.2.1⟩
      · rw [hz2 y hy, hd2 y hy]; exact ⟨by simp, hp1 _ y, by simp [Om_zero]⟩
      · obtain ⟨v, e, hg, _, h1, h2, _⟩ := h3 y hy
        rw [h1, h2]; exact ⟨hg.1, hg.2.1.le, hg.2.2.1⟩
    obtain ⟨z', d', hz'c, hd'c, hz'1, hd'1, hrel, hzB, hdB⟩ :=
      cyl_ext (k + 1) ((hS1.union hS2).union hS3) hzc hdc (fun y hy => (hall y hy).1)
        (fun y hy => (hall y hy).2.1) (fun y hy => (hall y hy).2.2)
    let R : Y → ℕ → ℂ := fun y j =>
      if j = k then ((1 - ‖ze k (d' y)‖ : ℝ) : ℂ) * ed k (d' y)
      else if j = k + 1 then ((1 - ‖z' y‖ : ℝ) : ℂ) * ze k (d' y)
      else if j = k + 2 then z' y else 0
    have hR0 : ∀ y, z' y = 0 → R y = q k (d' y) := by
      intro y hy
      funext j
      simp only [R, q, pr, hy]
      split_ifs <;> simp
    have hdn : ∀ y, z' y ≠ 0 → ‖d' y‖ = 1 := by
      intro y hy
      have := congrArg norm (hrel y)
      rw [norm_mul, Om_norm, Complex.norm_real, norm_norm] at this
      have h0 : ‖z' y‖ ≠ 0 := by simpa using hy
      exact mul_left_cancel₀ h0 (by rw [this, mul_one])
    have hR1 : ∀ y, ‖d' y‖ = 1 → R y = pr (k + 1) (((1 - ‖z' y‖ : ℝ) : ℂ) * d' y) (z' y) := by
      intro y hy
      funext j
      simp only [R, pr, ze_one k _ hy, hy]
      by_cases h1 : j = k
      · subst h1; simp; omega
      · simp [h1]
    refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a1 := (ze_cont k).comp hd'c
      have a2 := (ed_cont k).comp hd'c
      apply continuous_pi
      intro j
      simp only [R]
      simp only [Function.comp_def] at a1 a2
      split_ifs
      · fun_prop
      · fun_prop
      · exact hz'c
      · exact continuous_const
    · intro y
      by_cases hy : z' y = 0
      · rw [hR0 y hy]; exact q_mem k (hd'1 y)
      · have := hdn y hy
        rw [hR1 y this]
        exact Or.inr ⟨k + 1, _, _, ⟨hz'1 y, this, hrel y, by simp⟩, rfl⟩
    · intro y hy h1 h2
      have hyS : y ∈ S3 := ⟨hy, h1, h2⟩
      obtain ⟨v, e, hg, he, hz, hd, _⟩ := h3 y hyS
      have b1 : z' y = v := (hzB y (Or.inr hyS)).trans hz
      have b2 : d' y = e := (hdB y (Or.inr hyS)).trans hd
      rw [hR1 y (by rw [b2]; exact hg.2.1), b1, b2, he]
    · intro y hy
      have hyS : y ∈ S1 := hy
      have b1 : z' y = _ := (hzB y (Or.inl (Or.inl hyS))).trans (hz1 y hyS)
      have b2 : d' y = _ := (hdB y (Or.inl (Or.inl hyS))).trans (hd1 y hyS)
      rw [hR1 y (by rw [b2]; exact (zed_good _ _ (hp1 _ y)).2.1), b1, b2]
      rfl
    · intro k' hk' y hy
      obtain rfl : k = k' := by omega
      have hyS : y ∈ S2 := hy
      have b1 : z' y = _ := (hzB y (Or.inl (Or.inr hyS))).trans (hz2 y hyS)
      have b2 : d' y = _ := (hdB y (Or.inl (Or.inr hyS))).trans (hd2 y hyS)
      rw [hR0 y b1, b2]
    · intro y j hj
      simp only [R]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end ext

theorem XX_ext {Y : Type*} [MetricSpace Y] {A : Set Y} (hA : IsClosed A) (hne : A.Nonempty)
    {f : Y → ℕ → ℂ} (hf : ContinuousOn f A) (hfX : ∀ y ∈ A, f y ∈ XX) :
    ∃ F : Y → ℕ → ℂ, Continuous F ∧ (∀ y, F y ∈ XX) ∧ ∀ y ∈ A, F y = f y := by
  have hpe : ∀ j, ∃ G : Y → ℂ, Continuous G ∧ (∀ y, ‖G y‖ ≤ 1) ∧ ∀ y ∈ A, G y = f y j :=
    fun j => tz hA ((continuous_apply j).comp_continuousOn hf) fun y hy => XX_norm (hfX y hy) j
  choose p hpc hp1 hpA using hpe
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨A.restrict fun y => Hf (f y), (Hf_cont.comp_continuousOn hf).restrict⟩ : C(A, ℝ))
  have hgA : ∀ y ∈ A, g y = Hf (f y) := fun y hy => congrArg (fun f : C(A, ℝ) => f ⟨y, hy⟩) hg
  let h : Y → ℝ := fun y => min 1 (max 0 (g y) + Metric.infDist y A)
  have hc : Continuous h := by
    have := Metric.continuous_infDist_pt A
    fun_prop
  have hh1 : ∀ y, h y ≤ 1 := fun y => min_le_left _ _
  have hh0 : ∀ y, 0 ≤ h y := fun y =>
    le_min zero_le_one (add_nonneg (le_max_left _ _) Metric.infDist_nonneg)
  have hhA : ∀ y ∈ A, h y = Hf (f y) := by
    intro y hy
    simp only [h]
    rw [Metric.infDist_zero_of_mem hy, hgA y hy, add_zero, max_eq_right (Hf_le_one (hfX y hy)).1,
      min_eq_right (Hf_le_one (hfX y hy)).2]
  choose R hRc hRX hRA hRl hRu hRz using fun n => slab_map hA hfX hpc hp1 hpA hc hhA n
  have hex : ∀ y, 0 < h y → ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < h y ∧ h y ≤ (1 / 2 : ℝ) ^ n :=
    fun y hy => exists_nat_pow_near_of_lt_one hy (hh1 y) (by norm_num) (by norm_num)
  classical
  let F : Y → ℕ → ℂ := fun y => if hy : 0 < h y then R (hex y hy).choose y else 0
  let S : ℕ → Set Y := fun n => {y | (1 / 2 : ℝ) ^ (n + 1) ≤ h y ∧ h y ≤ (1 / 2 : ℝ) ^ n}
  have hS : ∀ n, IsClosed (S n) := fun n =>
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hF : ∀ n, ∀ y ∈ S n, F y = R n y := by
    rintro n y ⟨h1, h2⟩
    have hy : 0 < h y := lt_of_lt_of_le (by positivity) h1
    simp only [F, dif_pos hy]
    obtain ⟨m1, m2⟩ := (hex y hy).choose_spec
    generalize (hex y hy).choose = m at m1 m2
    have hmn : m ≤ n + 1 := pw_le.1 (h1.trans m2)
    have hnm : n < m + 1 := by
      by_contra hh
      exact absurd (h2.trans (pw_le.2 (not_lt.1 hh))) (not_le.2 m1)
    rcases (by omega : m = n ∨ m = n + 1) with rfl | rfl
    · rfl
    · have : h y = (1 / 2 : ℝ) ^ (n + 1) := le_antisymm m2 h1
      rw [hRl n y this, hRu (n + 1) n rfl y this]
  have hF0 : ∀ y, h y = 0 → F y = 0 := fun y hy => by simp [F, hy]
  have hSn : ∀ y, 0 < h y → ∃ n, y ∈ S n := fun y hy => by
    obtain ⟨n, h1, h2⟩ := hex y hy; exact ⟨n, h1.le, h2⟩
  have hFS : ∀ n, ContinuousOn F (S n) := fun n => (hRc n).continuousOn.congr (hF n)
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    rcases (hh0 y).eq_or_lt with hy | hy
    · rw [ContinuousAt, hF0 y hy.symm, nhds_pi, tendsto_pi]
      intro j
      have hev : ∀ᶠ y' in 𝓝 y, h y' < (1 / 2 : ℝ) ^ (j + 3) :=
        hc.continuousAt.eventually_lt continuousAt_const (by rw [← hy]; positivity)
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with y' hy'
      rcases (hh0 y').eq_or_lt with h' | h'
      · rw [hF0 y' h'.symm]
      · obtain ⟨n, hn⟩ := hSn y' h'
        have hn3 : j + 3 < n + 1 := by
          by_contra hh
          exact absurd ((pw_le.2 (not_lt.1 hh)).trans hn.1) (not_le.2 hy')
        rw [hF n y' hn, hRz n y' j (by omega)]; rfl
    · obtain ⟨n, h1, h2⟩ := hex y hy
      cases n with
      | zero =>
        refine (hFS 0).continuousAt ?_
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h1] with y' hy'
        exact ⟨hy'.le, by simpa using hh1 y'⟩
      | succ n =>
        refine (ContinuousOn.union_of_isClosed (hFS (n + 1)) (hFS n) (hS _) (hS _)).continuousAt ?_
        have h3 : h y < (1 / 2 : ℝ) ^ n := lt_of_le_of_lt h2 (by
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
          rw [pow_succ]; linarith)
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h1,
          hc.continuousAt.eventually_lt continuousAt_const h3] with y' a1 a2
        rcases le_total (h y') ((1 / 2 : ℝ) ^ (n + 1)) with h | h
        · exact Or.inl ⟨a1.le, h⟩
        · exact Or.inr ⟨h, a2.le⟩
  · intro y
    rcases (hh0 y).eq_or_lt with hy | hy
    · rw [hF0 y hy.symm]; exact Or.inl rfl
    · obtain ⟨n, hn⟩ := hSn y hy
      rw [hF n y hn]; exact hRX n y
  · intro y hyA
    rcases (hh0 y).eq_or_lt with hy | hy
    · rw [hF0 y hy.symm]
      exact (Hf_eq_zero (hfX y hyA) (by rw [← hhA y hyA, ← hy])).symm
    · obtain ⟨n, hn⟩ := hSn y hy
      rw [hF n y hn]; exact hRA n y hyA hn.1 hn.2

/-! ### The obstruction -/

theorem no_null {V : Type*} [TopologicalSpace V] [ContractibleSpace V] {γ : Circle → V}
    (hγ : Continuous γ) {Φ : V → ℂ} (hΦ : Continuous Φ) (h0 : ∀ v, Φ v ≠ 0) (a : ℂ)
    (h : ∀ w : Circle, Φ (γ w) = a * (w : ℂ)) : False := by
  let g : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨Φ (γ w), h0 _⟩, by fun_prop⟩
  let G : C(V, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨Φ w, h0 _⟩, by fun_prop⟩
  have hn : g.Nullhomotopic :=
    ((id_nullhomotopic V).comp_right G).comp_left ⟨γ, hγ⟩
  obtain ⟨y, hy⟩ := hn
  obtain ⟨H⟩ := hy.symm
  have cov := Complex.isCoveringMap_exp
  obtain ⟨c, hcy⟩ : ∃ c : ℂ, Complex.exp c = y := ⟨Complex.log y, Complex.exp_log y.2⟩
  have H0 : ∀ w, H.toContinuousMap (0, w) =
      (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ((ContinuousMap.const Circle c) w) := by
    intro w
    apply Subtype.ext
    have := H.apply_zero w
    simp only [ContinuousMap.const_apply] at this ⊢
    rw [hcy]; exact congrArg Subtype.val this
  let L := cov.liftHomotopy H.toContinuousMap (ContinuousMap.const Circle c) H0
  have hL : ∀ w, Complex.exp (L (1, w)) = a * (w : ℂ) := by
    intro w
    have h1 := congrFun (cov.liftHomotopy_lifts H.toContinuousMap _ H0) (1, w)
    have h2 := congrArg Subtype.val h1
    have h3 := congrArg Subtype.val (H.apply_one w)
    exact (h2.trans h3).trans (h w)
  have key : (fun t : ℝ => L (1, Circle.exp t)) =
      fun t : ℝ => L (1, 1) + (t : ℂ) * Complex.I := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp)
    funext t
    apply Subtype.ext
    change Complex.exp _ = Complex.exp _
    rw [hL, Complex.exp_add, hL, Circle.coe_exp]; simp
  have k2 := congrFun key (2 * Real.pi)
  simp only [Circle.exp_two_pi] at k2
  have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by simpa using k2
  simp [Real.pi_ne_zero] at this

theorem Om_surj (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) (h0 : n = 0 → w = 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ Om n a = w := by
  cases n with
  | zero => exact ⟨1, by simp, by simp [Om, h0 rfl]⟩
  | succ n =>
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
    have hb1 : ‖b‖ = 1 := by
      have := congrArg norm hb
      rw [norm_pow, hw] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    rcases le_total 0 b.im with h | h
    · refine ⟨b, hb1, ?_⟩
      have : sg b = b := by apply Complex.ext <;> simp [sg, abs_of_nonneg h]
      simp [Om, this, hb1, hb]
    · refine ⟨-b, by simpa using hb1, ?_⟩
      have : sg (-b) = -b := by apply Complex.ext <;> simp [sg, abs_of_nonpos h]
      simp [Om, this, hb1, hb]

theorem descent {T : Type*} [TopologicalSpace T] {j : T → ℕ → ℂ} (hj : IsEmbedding j)
    (hjX : ∀ t, j t ∈ XX) [ContractibleSpace T] (n : ℕ)
    (hc : ∀ w : ℂ, ‖w‖ = 1 → ∃ t, j t = pr (n + 1) w 0) {w0 : ℂ} (hw0 : ‖w0‖ = 1)
    (h0 : n = 0 → w0 = 1) : ∃ t, j t = pr n w0 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, hOa⟩ := Om_surj n hw0 h0
  let ca : ℂ := (starRingEnd ℂ) a
  have hca : ca * a = 1 := by
    simp only [ca]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have hca0 : ca ≠ 0 := left_ne_zero_of_mul_eq_one hca
  let A1 : (ℕ → ℂ) → ℂ := fun z =>
    ca * z (n + 1) - ((‖z n - ((1 - ‖z (n + 1)‖ : ℝ) : ℂ) * w0‖ : ℝ) : ℂ)
  let A2 : (ℕ → ℂ) → ℂ := fun z =>
    ca * (((1 - ‖z (n + 2)‖ : ℝ) : ℂ) * z (n + 1) +
      2 * Complex.I * ((1 - ‖z (n + 2)‖ : ℝ) : ℂ) * sg (z (n + 2)) - ((‖z (n + 2)‖ : ℝ) : ℂ) ^ 2)
  have hA1 : Continuous A1 := by fun_prop
  have hA2 : Continuous A2 := by
    have := sg_cont.comp (continuous_apply (A := fun _ : ℕ => ℂ) (n + 2))
    simp only [Function.comp_def] at this
    fun_prop
  classical
  let Φ : T → ℂ := fun t => if (1 / 2 : ℝ) ^ (n + 1) ≤ Hf (j t) then A1 (j t) else
    if (1 / 2 : ℝ) ^ (n + 2) ≤ Hf (j t) then A2 (j t) else -ca
  have hHj : Continuous fun t => Hf (j t) := Hf_cont.comp hj.continuous
  have hlt : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    rw [pow_succ _ (n + 1)]; linarith
  have hA1v : ∀ w : ℂ, ‖w‖ = 1 → A1 (pr (n + 1) w 0) = ca * w := by
    intro w hw
    simp only [A1]
    rw [pr_a, pr_c _ _ (by omega) (by omega), hw]; simp
  have hA2v : ∀ w : ℂ, A2 (pr (n + 1) w 0) = ca * w := by
    intro w
    simp only [A2]
    rw [pr_a, pr_b]; simp [sg]
    left; apply Complex.ext <;> simp
  have hΦ : Continuous Φ := by
    refine Continuous.if_le (hA1.comp hj.continuous) (Continuous.if_le (hA2.comp hj.continuous)
      continuous_const continuous_const hHj ?_) continuous_const hHj ?_
    · intro t ht
      obtain ⟨w, hw, he⟩ := level (hjX t) (n := n + 1) ht.symm
      simp only [Function.comp_apply, he, A2]
      rw [pr_a, pr_c _ _ (by omega) (by omega), hw]; simp
    · intro t ht
      obtain ⟨w, hw, he⟩ := level (hjX t) (n := n) ht.symm
      rw [if_pos (by rw [← ht]; exact hlt.le)]
      simp only [Function.comp_apply, he]
      rw [hA1v w hw, hA2v w]
  have hΦ0 : ∀ t, Φ t ≠ 0 := by
    intro t
    have hX := hjX t
    have hp := hno t
    simp only [Φ]
    split_ifs with h1 h2
    · by_cases h3 : Hf (j t) ≤ (1 / 2 : ℝ) ^ n
      · obtain ⟨v, d, hg, he⟩ := slab hX h1 h3
        rw [he] at hp ⊢
        simp only [A1]
        rw [pr_a, pr_b]
        intro hz
        have hs : (0 : ℝ) ≤ 1 - ‖v‖ := by linarith [hg.1]
        set r : ℝ := ‖((1 - ‖v‖ : ℝ) : ℂ) * d - ((1 - ‖v‖ : ℝ) : ℂ) * w0‖ with hr
        have hr0 : 0 ≤ r := norm_nonneg _
        have hv : v = (r : ℂ) * a := by
          have : ca * v = r := sub_eq_zero.1 hz
          calc v = (ca * a) * v := by rw [hca, one_mul]
            _ = (ca * v) * a := by ring
            _ = _ := by rw [this]
        have hvn : ‖v‖ = r := by
          rw [hv, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
        have hrd : (r : ℂ) * d = r * w0 := by
          have := hg.2.2.1
          rwa [hvn, hv, Om_smul n hr0, hOa] at this
        by_cases hrz : r = 0
        · have hv0 : v = 0 := by rw [hv, hrz]; simp
          subst hv0
          rw [hr] at hrz
          have : d = w0 := by simpa [sub_eq_zero] using hrz
          apply hp; rw [this]; simp
        · have : d = w0 := mul_left_cancel₀ (by exact_mod_cast hrz) hrd
          apply hrz; rw [hr, this]; simp
      · have hpos : 0 < Hf (j t) := lt_of_lt_of_le (by positivity) h1
        obtain ⟨m, m1, m2⟩ := exists_nat_pow_near_of_lt_one hpos (Hf_le_one hX).2
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        have hmn : m < n := by
          by_contra hh
          exact h3 (m2.trans (pw_le.2 (not_lt.1 hh)))
        obtain ⟨v, d, hg, he⟩ := slab hX m1.le m2
        rw [he] at hp ⊢
        simp only [A1]
        rw [pr_c (j := n + 1) _ _ (by omega) (by omega)]
        intro hz
        have hz' : pr m (((1 - ‖v‖ : ℝ) : ℂ) * d) v n = w0 := by
          simpa [sub_eq_zero] using hz
        by_cases hnm : n = m + 1
        · subst hnm
          rw [pr_b] at hz'
          subst hz'
          apply hp; rw [hw0]; simp [pr_shift]
        · rw [pr_c _ _ (by omega) hnm] at hz'
          rw [← hz'] at hw0; simp at hw0
    · obtain ⟨v, d, hg, he⟩ := slab hX h2 (not_le.1 h1).le
      rw [he]
      simp only [A2]
      rw [pr_a, pr_b]
      refine mul_ne_zero hca0 fun hz => ?_
      by_cases hv : v = 0
      · subst hv
        have hd : d = 0 := by
          have : sg 0 = 0 := by rw [← norm_eq_zero, sg_norm, norm_zero]
          simpa [this] using hz
        have := hg.2.1
        rw [hd] at this; simp at this
      · have hs0 : (0 : ℝ) < ‖v‖ := by simpa using hv
        have hs0' : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
        have hrel : (‖v‖ : ℂ) ^ 2 * d = sg v ^ 2 := by
          have := hg.2.2.1
          simp only [Om] at this
          rw [sq, mul_assoc, this]; field_simp
        have hsq : (((1 - ‖v‖ : ℝ) : ℂ) * sg v + Complex.I * (‖v‖ : ℂ) ^ 2) ^ 2 = 0 := by
          have e : (((1 - ‖v‖ : ℝ) : ℂ) * sg v + Complex.I * (‖v‖ : ℂ) ^ 2) ^ 2 =
              (‖v‖ : ℂ) ^ 2 * (((1 - ‖v‖ : ℝ) : ℂ) * (((1 - ‖v‖ : ℝ) : ℂ) * d) +
                2 * Complex.I * ((1 - ‖v‖ : ℝ) : ℂ) * sg v - (‖v‖ : ℂ) ^ 2) := by
            linear_combination (-((1 - ‖v‖ : ℝ) : ℂ) ^ 2) * hrel + (‖v‖ : ℂ) ^ 4 * Complex.I_sq
          rw [e, hz, mul_zero]
        have him := congrArg Complex.im (pow_eq_zero_iff (two_ne_zero)|>.1 hsq)
        have him' : (1 - ‖v‖) * |v.im| + ‖v‖ ^ 2 = 0 := by
          rw [← Complex.ofReal_pow] at him
          simpa [sg, -Complex.ofReal_pow] using him
        have : 0 ≤ (1 - ‖v‖) * |v.im| := mul_nonneg (by linarith [hg.1]) (abs_nonneg _)
        have : 0 < ‖v‖ ^ 2 := by positivity
        linarith
    · simpa using hca0
  choose γ hγ using fun w : Circle => hc (w : ℂ) (Circle.norm_coe w)
  have hγc : Continuous γ := by
    rw [hj.continuous_iff]
    have : j ∘ γ = fun w : Circle => pr (n + 1) (w : ℂ) 0 := funext hγ
    rw [this]
    exact pr_cont _ (by fun_prop) continuous_const
  refine no_null hγc hΦ hΦ0 ca fun w => ?_
  have hH : Hf (j (γ w)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hγ, Hf_pr _ (Circle.norm_coe w).le (by simp), Circle.norm_coe]; simp
  simp only [Φ]
  rw [if_pos hH.ge, hγ, hA1v _ (Circle.norm_coe w)]

theorem circ_mem (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : pr (n + 1) w 0 ∈ XX :=
  Or.inr ⟨n + 1, 0, w, ⟨by simp, hw, by simp [Om_zero], by simp⟩, by simp⟩

theorem one_mem : pr 0 1 0 ∈ XX :=
  Or.inr ⟨0, 0, 1, ⟨by simp, by simp, by simp [Om_zero], by simp⟩, by simp⟩

/-- The compact space, lifted to an arbitrary universe. -/
abbrev TT : Type u := ULift.{u} XX

theorem TT_emb : IsEmbedding (fun t : TT.{u} => (t.down : ℕ → ℂ)) :=
  IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding

instance : CompactSpace TT.{u} :=
  haveI : CompactSpace XX := isCompact_iff_compactSpace.1 XX_compact
  Homeomorph.ulift.symm.compactSpace

instance : TopologicalSpace.MetrizableSpace TT.{u} := TT_emb.metrizableSpace

theorem no_small {V : Set TT.{u}} (hV : V ∈ 𝓝 (⟨⟨0, Or.inl rfl⟩⟩ : TT.{u}))
    (hU : V ⊆ {t | ‖(t.down : ℕ → ℂ) 0‖ < 1}) [ContractibleSpace V] : False := by
  have hj : IsEmbedding (fun t : V => (t.1.down : ℕ → ℂ)) := TT_emb.comp IsEmbedding.subtypeVal
  have hstart : ∃ N : ℕ, ∀ w : ℂ, ‖w‖ = 1 → ∃ t : V, (t.1.down : ℕ → ℂ) = pr (N + 1) w 0 := by
    rw [TT_emb.nhds_eq_comap, mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    change W ∈ 𝓝 (0 : ℕ → ℂ) at hW
    rw [nhds_pi, Filter.mem_pi] at hW
    obtain ⟨I, hI, t, ht, hsub⟩ := hW
    obtain ⟨N, hN⟩ := hI.bddAbove
    refine ⟨N, fun w hw => ⟨⟨⟨⟨_, circ_mem N hw⟩⟩, hWV ?_⟩, rfl⟩⟩
    apply hsub
    intro i hi
    have := hN hi
    change pr (N + 1) w 0 i ∈ t i
    rw [pr_c _ _ (by omega) (by omega)]
    exact mem_of_mem_nhds (ht i)
  obtain ⟨N, hN⟩ := hstart
  have hdown : ∀ w : ℂ, ‖w‖ = 1 → ∃ t : V, (t.1.down : ℕ → ℂ) = pr (0 + 1) w 0 := by
    induction N with
    | zero => exact hN
    | succ N ih =>
      exact ih fun w hw => descent hj (fun t => t.1.down.2) (N + 1) hN hw (by simp)
  obtain ⟨t, ht⟩ := descent hj (fun t => t.1.down.2) 0 hdown (w0 := 1) (by simp) (fun _ => rfl)
  have h1 := hU t.2
  simp only [mem_setOf_eq] at h1
  have h2 : (t.1.down : ℕ → ℂ) 0 = 1 := by rw [ht]; exact pr_a _ _ _
  rw [h2] at h1; simp at h1

theorem TT_retract {Y : Type*} [MetricSpace Y] {e : TT.{u} → Y} (he : IsClosedEmbedding e) :
    ∃ r : Y → TT.{u}, Continuous r ∧ ∀ x, r (e x) = x := by
  classical
  let x0 : TT.{u} := ⟨⟨0, Or.inl rfl⟩⟩
  let f : Y → ℕ → ℂ := fun y => if h : ∃ x, e x = y then (h.choose.down : ℕ → ℂ) else 0
  have hfe : ∀ x, f (e x) = x.down := by
    intro x
    have h : ∃ x', e x' = e x := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    rw [he.injective h.choose_spec]
  have hf : ContinuousOn f (range e) := by
    rw [← image_univ, he.isInducing.continuousOn_image_iff, continuousOn_univ]
    have : f ∘ e = fun x => (x.down : ℕ → ℂ) := funext hfe
    rw [this]; exact TT_emb.continuous
  obtain ⟨F, hF, hFX, hFe⟩ := XX_ext he.isClosed_range ⟨e x0, mem_range_self _⟩ hf (by
    rintro _ ⟨x, rfl⟩; rw [hfe]; exact x.down.2)
  refine ⟨fun y => ⟨⟨F y, hFX y⟩⟩, TT_emb.continuous_iff.2 hF, fun x => ?_⟩
  apply TT_emb.injective
  exact (hFe _ (mem_range_self x)).trans (hfe x)

end OMA.P_mo_37380

open OMA.P_mo_37380

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37380.main) := by
  intro h
  letI : MetricSpace TT := TopologicalSpace.metrizableSpaceMetric TT
  obtain ⟨V, h0, hsub, hV, _⟩ := h TT (by
    intro Y _ _ e he
    obtain ⟨r, hr, hre⟩ := TT_retract he
    exact ⟨univ, subset_univ _, isOpen_univ, fun y => r y, hr.comp continuous_subtype_val,
      fun x => hre x⟩) ⟨⟨0, Or.inl rfl⟩⟩ {t | ‖(t.down : ℕ → ℂ) 0‖ < 1}
    ((isOpen_lt ((continuous_apply 0).comp TT_emb.continuous).norm continuous_const).mem_nhds
      (by simp))
  exact no_small h0 hsub
