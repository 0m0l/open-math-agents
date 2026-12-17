import OMAStatements.S_mo_400841
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.D400841

/-- Sequences bounded by `b` below index `k`. -/
def P (b : ℕ → ℕ) (k : ℕ) : Set (ℕ → ℕ) := {z | ∀ i < k, z i ≤ b i}

/-- Sequences bounded by `b` everywhere. -/
def L (b : ℕ → ℕ) : Set (ℕ → ℕ) := {z | ∀ i, z i ≤ b i}

theorem subseq (w : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (h : ∀ i, ∀ᶠ n in atTop, w n i ≤ b i) :
    ∃ z, (∀ i, z i ≤ b i) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 z) := by
  choose N hN using fun i => eventually_atTop.mp (h i)
  let c : ℕ → ℕ := fun i => b i + ∑ n ∈ Finset.range (N i), w n i
  have hS : IsCompact (Set.pi univ (fun i => Set.Iic (c i))) :=
    isCompact_univ_pi (fun i => (Set.finite_Iic (c i)).isCompact)
  have hw : ∀ n, w n ∈ Set.pi univ (fun i => Set.Iic (c i)) := by
    intro n i _
    simp only [Set.mem_Iic, c]
    by_cases hn : N i ≤ n
    · exact le_trans (hN i n hn) (Nat.le_add_right _ _)
    · have : w n i ≤ ∑ m ∈ Finset.range (N i), w m i :=
        Finset.single_le_sum (f := fun m => w m i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
  obtain ⟨z, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hw
  refine ⟨z, fun i => ?_, φ, hφ, hlim⟩
  have ht : Tendsto (fun n => w (φ n) i) atTop (𝓝 (z i)) :=
    ((continuous_apply i).tendsto z).comp hlim
  have hev : ∀ᶠ n in atTop, w (φ n) i ∈ {m : ℕ | m ≤ b i} := by
    filter_upwards [eventually_ge_atTop (N i)] with n hn
    exact hN i (φ n) (le_trans hn (hφ.id_le n))
  exact (isClosed_discrete {m : ℕ | m ≤ b i}).mem_of_tendsto ht hev


section
variable {X : Type*} [MetricSpace X]

theorem inter_closure_subset (f : (ℕ → ℕ) → X) (hf : Continuous f) (b : ℕ → ℕ) :
    (⋂ k, closure (f '' P b k)) ⊆ f '' L b := by
  intro x hx
  rw [Set.mem_iInter] at hx
  have : ∀ k : ℕ, ∃ w ∈ P b k, dist x (f w) < 1 / ((k:ℝ) + 1) := by
    intro k
    obtain ⟨y, ⟨w, hw, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hx k) (1 / ((k:ℝ) + 1)) (by positivity)
    exact ⟨w, hw, hd⟩
  choose w hwP hwd using this
  obtain ⟨z, hz, φ, hφ, hlim⟩ := subseq w b (fun i => by
    filter_upwards [eventually_gt_atTop i] with n hn
    exact hwP n i hn)
  refine ⟨z, hz, ?_⟩
  have h1 : Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := (hf.tendsto z).comp hlim
  have h2 : Tendsto (fun n => f (w (φ n))) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    calc dist x (f (w (φ n))) < 1 / ((φ n : ℝ) + 1) := hwd (φ n)
      _ ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : N ≤ φ n := le_trans hn (hφ.id_le n)
          exact_mod_cast Nat.add_le_add_right this 1
      _ < ε := hN
  exact tendsto_nhds_unique h1 h2

/-- The closed set whose slices are the images of the compact sets `L b`. -/
def C (f : (ℕ → ℕ) → X) : Set (X × (ℕ → ℕ)) := {p | ∃ z, (∀ i, z i ≤ p.2 i) ∧ f z = p.1}

theorem C_closed (f : (ℕ → ℕ) → X) (hf : Continuous f) : IsClosed (C f) := by
  refine IsSeqClosed.isClosed ?_
  intro q p hq hlim
  choose z hz hfz using hq
  have hb : ∀ i, Tendsto (fun n => (q n).2 i) atTop (𝓝 (p.2 i)) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  obtain ⟨z0, hz0, φ, hφ, hl⟩ := subseq z p.2 (fun i => by
    have := hb i
    rw [nhds_discrete, tendsto_pure] at this
    filter_upwards [this] with n hn
    rw [← hn]
    exact hz n i)
  refine ⟨z0, hz0, ?_⟩
  have h1 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 (f z0)) := (hf.tendsto z0).comp hl
  have h2 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 p.1) := by
    simp_rw [hfz]
    exact ((continuous_fst.tendsto _).comp hlim).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

end

theorem P_zero (b : ℕ → ℕ) : P b 0 = univ := by
  ext z
  simp [P]

theorem P_eq_iUnion (b : ℕ → ℕ) (k : ℕ) :
    P b k = ⋃ m, P (Function.update b k m) (k + 1) := by
  ext z
  simp only [P, mem_setOf_eq, mem_iUnion]
  constructor
  · intro h
    refine ⟨z k, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_apply, if_neg (by omega)]
      exact h i hi
    · simp
  · rintro ⟨m, h⟩ i hi
    have := h i (by omega)
    rwa [Function.update_apply, if_neg (by omega)] at this

theorem P_mono (b : ℕ → ℕ) (k : ℕ) : Monotone (fun m => P (Function.update b k m) (k + 1)) := by
  intro m m' hmm z hz i hi
  refine le_trans (hz i hi) ?_
  simp only [Function.update_apply]
  split_ifs
  · exact hmm
  · exact le_rfl

section
variable {X : Type*} [MeasurableSpace X]

theorem step (μ : Measure X) (f : (ℕ → ℕ) → X) (b : ℕ → ℕ) (k : ℕ)
    (h : (1/2 : ENNReal) < μ (f '' P b k)) :
    ∃ m, (1/2 : ENNReal) < μ (f '' P (Function.update b k m) (k + 1)) := by
  rw [P_eq_iUnion, image_iUnion,
    Monotone.measure_iUnion (fun m m' hmm => image_mono (P_mono b k hmm))] at h
  exact lt_iSup_iff.mp h

open Classical in
/-- One step of the recursive choice of bounds. -/
noncomputable def nxt (μ : Measure X) (f : (ℕ → ℕ) → X) (b : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  if h : ∃ m, (1/2 : ENNReal) < μ (f '' P (Function.update b k m) (k + 1)) then
    Function.update b k h.choose else b

/-- The recursively chosen bounds. -/
noncomputable def g (μ : Measure X) (f : (ℕ → ℕ) → X) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 0
  | k + 1 => nxt μ f (g μ f k) k

theorem g_inv (μ : Measure X) (f : (ℕ → ℕ) → X) (h0 : (1/2 : ENNReal) < μ (f '' univ)) :
    ∀ k, (1/2 : ENNReal) < μ (f '' P (g μ f k) k) := by
  intro k
  induction k with
  | zero => simpa [g, P_zero] using h0
  | succ k ih =>
    have hs := step μ f _ k ih
    simp only [g, nxt, dif_pos hs]
    exact hs.choose_spec

theorem g_stable (μ : Measure X) (f : (ℕ → ℕ) → X) :
    ∀ k i, i < k → g μ f k i = g μ f (i + 1) i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have : g μ f (k + 1) i = g μ f k i := by
        simp only [g, nxt]
        split_ifs
        · rw [Function.update_apply, if_neg (by omega)]
        · rfl
      rw [this, ih i hi]
    · rfl

end

end OMA.D400841

open OMA.D400841 in
theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  have : PolishSpace OMA.S_mo_400841.I := isClosed_Icc.polishSpace
  have hN : ¬ Countable (ℕ → ℕ) := by
    intro hc
    obtain ⟨F, hF⟩ := exists_surjective_nat (ℕ → ℕ)
    obtain ⟨m, hm⟩ := hF (fun n => F n n + 1)
    have := congrFun hm m
    simp at this
  have hI : ¬ Countable OMA.S_mo_400841.I := by
    intro hc
    have := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [Cardinal.mk_Icc_real (by norm_num : (0:ℝ) < 1)] at this
    exact absurd this (not_le.mpr Cardinal.aleph0_lt_continuum)
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, hrange⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  let e : (ℕ → ℕ) ≃ᵐ OMA.S_mo_400841.I := PolishSpace.measurableEquivOfNotCountable hN hI
  let E := (MeasurableEquiv.refl OMA.S_mo_400841.I).prodCongr e
  have hBm : MeasurableSet (E '' C f) :=
    (MeasurableEquiv.measurableSet_image E).mpr (C_closed f hf).measurableSet
  have hmem : ∀ x b, (x, b) ∈ C f → (x, e b) ∈ E '' C f := fun x b h => ⟨(x, b), h, rfl⟩
  refine ⟨E '' C f, hBm, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨y, b⟩, ⟨z, -, hfz⟩, rfl⟩, rfl⟩
      rw [← hrange]
      exact ⟨z, hfz⟩
    · intro hx
      rw [← hrange] at hx
      obtain ⟨z, rfl⟩ := hx
      exact ⟨(f z, e z), hmem _ _ ⟨z, fun _ => le_rfl, rfl⟩, rfl⟩
  · intro μ _ _ hμA
    have h0 : (1/2 : ENNReal) < μ (f '' univ) := by
      rw [image_univ, hrange, hμA]
      exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    let b : ℕ → ℕ := fun i => g μ f (i + 1) i
    have hPb : ∀ k, P b k = P (g μ f k) k := by
      intro k
      ext z
      simp only [P, mem_setOf_eq]
      constructor
      · intro h i hi
        rw [g_stable μ f k i hi]
        exact h i hi
      · intro h i hi
        have := h i hi
        rwa [g_stable μ f k i hi] at this
    have hQ : ∀ k, (1/2 : ENNReal) < μ (f '' P b k) := fun k => by
      rw [hPb]
      exact g_inv μ f h0 k
    have hanti : Antitone (fun k => closure (f '' P b k)) := by
      intro k k' hkk
      apply closure_mono
      apply image_mono
      intro z hz i hi
      exact hz i (by omega)
    have hK : (1/2 : ENNReal) ≤ μ (⋂ k, closure (f '' P b k)) := by
      rw [hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      exact le_iInf fun k => le_trans (hQ k).le (measure_mono subset_closure)
    have hpos : (1/2 : ENNReal) ≤ μ (f '' L b) :=
      hK.trans (measure_mono (inter_closure_subset f hf b))
    refine ⟨e b, ?_⟩
    have hSm : MeasurableSet ((fun x : OMA.S_mo_400841.I => (x, e b)) ⁻¹' (E '' C f)) :=
      hBm.preimage measurable_prodMk_right
    have hfun : (fun x => (E '' C f).indicator (fun _ => (1:ℝ)) (x, e b)) =
        ((fun x : OMA.S_mo_400841.I => (x, e b)) ⁻¹' (E '' C f)).indicator (fun _ => (1:ℝ)) := by
      funext x
      rfl
    rw [hfun, integral_indicator_const _ hSm, smul_eq_mul, mul_one]
    have hLS : f '' L b ⊆ (fun x : OMA.S_mo_400841.I => (x, e b)) ⁻¹' (E '' C f) := by
      rintro x ⟨z, hz, rfl⟩
      exact hmem _ _ ⟨z, hz, rfl⟩
    have h2 := hpos.trans (measure_mono hLS)
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le (by norm_num) h2, measure_lt_top _ _⟩
