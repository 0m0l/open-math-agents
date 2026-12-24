import OMAStatements.S_mo_196134

-- mo-196134 is false (ZFC). Counterexample on Cantor space: graphs K_s of random parity maps, a universally null set S of
-- parameters (Grzegorek) whose projection is not null, and a Radon-type maximal estimate valid for all translates at once.
-- Credit: @amtamaddon

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.P196134

abbrev C := ℕ → Bool

lemma compact_ex {S X : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace X]
    (L : ℕ → S → Set X) (hL : ∀ k, IsLocallyConstant (L k))
    (hm : ∀ k s, MeasurableSet (L k s)) (anti : ∀ s, Antitone (fun k => L k s))
    (E : Set S) (hE : IsClosed E) (μ : Measure X) [IsFiniteMeasure μ] (ε : ℝ≥0∞) :
    (∃ s ∈ E, ε ≤ μ (⋂ k, L k s)) ↔ ∀ k, ∃ s ∈ E, ε ≤ μ (L k s) := by
  constructor
  · rintro ⟨s, hs, h⟩ k
    exact ⟨s, hs, h.trans (measure_mono (iInter_subset _ k))⟩
  · intro h
    have hcl : ∀ k, IsClosed (E ∩ {s | ε ≤ μ (L k s)}) := fun k =>
      hE.inter (show IsClosed {s | ε ≤ μ (L k s)} from ⟨(hL k) {A | ε ≤ μ A}ᶜ⟩)
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => E ∩ {s | ε ≤ μ (L k s)})
      (fun k s hs => ⟨hs.1, hs.2.trans (measure_mono (anti s (Nat.le_succ k)))⟩)
      (fun k => by obtain ⟨s, h1, h2⟩ := h k; exact ⟨s, h1, h2⟩)
      (hcl 0).isCompact hcl
    rw [mem_iInter] at hs
    refine ⟨s, (hs 0).1, ?_⟩
    exact ge_of_tendsto' (tendsto_measure_iInter_atTop (fun k => (hm k s).nullMeasurableSet)
      (anti s) ⟨0, measure_ne_top _ _⟩) (fun k => (hs k).2)

lemma meas_ex {S X : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace X]
    (L : S → Set X) (hL : IsLocallyConstant L)
    (hm : ∀ s, MeasurableSet (L s)) (E : Set S) (ε : ℝ≥0∞) :
    MeasurableSet {μ : Measure X | ∃ s ∈ E, ε ≤ μ (L s)} := by
  have : {μ : Measure X | ∃ s ∈ E, ε ≤ μ (L s)} = ⋃ A ∈ L '' E, {μ : Measure X | ε ≤ μ A} := by
    ext μ; simp
  rw [this]
  refine MeasurableSet.biUnion ((hL.range_finite.subset (image_subset_range _ _)).countable) ?_
  rintro _ ⟨s, _, rfl⟩
  exact measurableSet_le measurable_const (Measure.measurable_coe (hm s))

/-! ### coin measure -/

noncomputable def b2 : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure b2 := ⟨by
  simp only [b2, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma b2_singleton (b : Bool) : b2 {b} = 2⁻¹ := by
  cases b <;> simp [b2]

noncomputable def coin (ι : Type) : Measure (ι → Bool) := Measure.infinitePi (fun _ => b2)

instance (ι : Type) : IsProbabilityMeasure (coin ι) := by unfold coin; infer_instance

lemma coin_cyl {ι : Type} (s : Finset ι) (v : ι → Bool) :
    coin ι {w | ∀ i ∈ s, w i = v i} = 2⁻¹ ^ s.card := by
  have := Measure.infinitePi_pi (μ := fun _ : ι => b2) (s := s) (t := fun i => {v i})
    (fun i _ => measurableSet_singleton _)
  simp only [b2_singleton, Finset.prod_const] at this
  rw [← this]; rfl

lemma coin_null_of_le {A : ℝ≥0∞} (h : ∀ n : ℕ, A ≤ 2⁻¹ ^ n) : A = 0 := by
  have := ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 (by norm_num) : (2⁻¹ : ℝ≥0∞) < 1)) h
  simpa using this

lemma coin_singleton (v : C) : coin ℕ {v} = 0 := by
  refine coin_null_of_le fun n => ?_
  have := coin_cyl (Finset.range n) v
  rw [Finset.card_range] at this
  rw [← this]
  refine measure_mono ?_
  rintro _ rfl i _; rfl

/-! ### Universally null set -/

def Bad (E : Set C) : Prop :=
  ∃ Θ : Measure C, IsFiniteMeasure Θ ∧ (∀ e ∈ E, Θ {e} = 0) ∧ Θ E ≠ 0

lemma exists_min_bad : ∃ E : Set C, Bad E ∧ ∀ E' : Set C, Cardinal.mk E' < Cardinal.mk E → ¬ Bad E' := by
  have hne : ({E | Bad E} : Set (Set C)).Nonempty :=
    ⟨univ, coin ℕ, inferInstance, fun e _ => coin_singleton e, by simp⟩
  obtain ⟨E, hE, h⟩ := (InvImage.wf (fun E : Set C => Cardinal.mk E) Cardinal.lt_wf).has_min _ hne
  exact ⟨E, hE, fun E' h1 h2 => h E' h2 h1⟩

lemma codes (Θ : Measure C) [IsFiniteMeasure Θ] : ∃ D : Set (C × C), MeasurableSet D ∧
    (∀ c, Θ {x | (x, c) ∈ D} = 0) ∧ ∀ G : Set C, Θ G = 0 → ∃ c, ∀ x ∈ G, (x, c) ∈ D := by
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis C
  have hBo : ∀ i, IsOpen (B i) := fun i => hB.isOpen ⟨i, rfl⟩
  let D0 : Set (C × C) := {p | ∀ n, ∃ i, p.2 (Nat.pair n i) = true ∧ p.1 ∈ B i}
  have hD0 : MeasurableSet D0 := by
    have : D0 = ⋂ n, ⋃ i, ({p : C × C | p.2 (Nat.pair n i) = true} ∩ {p | p.1 ∈ B i}) := by
      ext p; simp [D0]
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_
    refine MeasurableSet.inter ?_ (measurable_fst (hBo i).measurableSet)
    exact (show Measurable fun p : C × C => p.2 (Nat.pair n i) by fun_prop) (measurableSet_singleton true)
  have hV : MeasurableSet {c : C | Θ {x | (x, c) ∈ D0} = 0} :=
    (measurable_measure_prodMk_right hD0) (measurableSet_singleton 0)
  refine ⟨D0 ∩ {p | Θ {x | (x, p.2) ∈ D0} = 0}, hD0.inter (measurable_snd hV), ?_, ?_⟩
  · intro c
    by_cases hc : Θ {x | (x, c) ∈ D0} = 0
    · exact measure_mono_null (fun x hx => hx.1) hc
    · convert measure_empty (μ := Θ)
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_empty_iff_false, iff_false]
      exact fun h => hc h.2
  · intro G hG
    have : ∀ n : ℕ, ∃ U ⊇ G, IsOpen U ∧ Θ U < 2⁻¹ ^ n := fun n =>
      G.exists_isOpen_lt_of_lt _ (by rw [hG]; exact ENNReal.pow_pos (by simp) n)
    choose U hGU hUo hU using this
    classical
    let c : C := fun m => decide (B m.unpair.2 ⊆ U m.unpair.1)
    have h1 : ∀ x n, (∃ i, c (Nat.pair n i) = true ∧ x ∈ B i) ↔ x ∈ U n := by
      intro x n
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [c, Nat.unpair_pair, decide_eq_true_eq] at hi
        exact hi hx
      · intro hx
        obtain ⟨_, ⟨i, rfl⟩, h2, h3⟩ := hB.exists_subset_of_mem_open hx (hUo n)
        exact ⟨i, by simpa [c] using h3, h2⟩
    refine ⟨c, fun x hx => ⟨fun n => (h1 x n).2 (hGU n hx), ?_⟩⟩
    refine coin_null_of_le fun n => (measure_mono ?_).trans (hU n).le
    intro y hy
    exact (h1 y n).1 (hy n)

theorem grz : ∃ (Θ : Measure C) (S : Set (C × C)), IsFiniteMeasure Θ ∧ (∀ x, Θ {x} = 0) ∧
    (∀ Ξ : Measure (C × C), IsFiniteMeasure Ξ → (∀ s ∈ S, Ξ {s} = 0) → Ξ S = 0) ∧
    ∀ N : Set C, Θ N = 0 → ∃ s ∈ S, s.1 ∉ N := by
  obtain ⟨E, ⟨Θ0, hf, hE0, hE1⟩, hmin⟩ := exists_min_bad
  -- remove atoms
  have hcount : {x : C | 0 < Θ0 {x}}.Countable := 
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := Θ0) (As := fun x : C => {x})
      (fun x => measurableSet_singleton x) (fun x y h => by simpa using h)
  set P := {x : C | 0 < Θ0 {x}} with hP
  have hPm : MeasurableSet P := hcount.measurableSet
  let Θ := Θ0.restrict Pᶜ
  have hΘE : Θ E ≠ 0 := by
    have : Θ E = Θ0 E := by
      rw [Measure.restrict_apply' hPm.compl]
      congr 1
      refine inter_eq_left.2 fun e he => ?_
      simp [hP, hE0 e he]
    rwa [this]
  have hΘ1 : ∀ x, Θ {x} = 0 := by
    intro x
    rw [Measure.restrict_apply' hPm.compl]
    by_cases hx : x ∈ P
    · convert measure_empty (μ := Θ0)
      ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h⟩; exact h hx
    · refine measure_mono_null inter_subset_left ?_
      simpa [hP] using hx
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq E
  have hseg : ∀ e : E, Cardinal.mk {e' : E | r e' e} < Cardinal.mk E := fun e => by
    have := Cardinal.card_typein_lt (r := r) e hr
    exact this
  -- small sets are null
  have small : ∀ e : E, ∀ (Ξ : Measure C), IsFiniteMeasure Ξ → ∀ g : E → C,
      (∀ e', r e' e → Ξ {g e'} = 0) → Ξ (g '' {e' | r e' e}) = 0 := by
    intro e Ξ hΞ g hg
    by_contra hne
    refine hmin _ (lt_of_le_of_lt Cardinal.mk_image_le (hseg e)) ⟨Ξ, hΞ, ?_, hne⟩
    rintro _ ⟨e', he', rfl⟩; exact hg e' he'
  obtain ⟨D, hD, hD0, hDc⟩ := codes Θ
  have : ∀ e : E, ∃ c, ∀ x ∈ ((↑) : E → C) '' {e' | r e' e}, (x, c) ∈ D := fun e =>
    hDc _ (small e Θ inferInstance _ fun e' _ => hΘ1 _)
  choose c hc using this
  refine ⟨Θ, range fun e : E => ((e : C), c e), inferInstance, hΘ1, ?_, ?_⟩
  · intro Ξ hΞ hS
    let Q : Set (C × (C × C)) := {p | (p.1, p.2.2) ∈ D}
    have hQ : MeasurableSet Q := by
      have : Measurable fun p : C × (C × C) => (p.1, p.2.2) := by fun_prop
      exact this hD
    have h0 : (Θ.prod Ξ) Q = 0 := by
      rw [Measure.prod_apply_symm hQ]
      simp only [lintegral_eq_zero_iff (measurable_measure_prodMk_right hQ)]
      exact Eventually.of_forall fun s => hD0 s.2
    have h1 := Measure.measure_ae_null_of_prod_null h0
    have h2 : ∃ e ∈ E, Ξ (Prod.mk e ⁻¹' Q) = 0 := by
      by_contra hcon
      push Not at hcon
      exact hΘE (measure_mono_null (fun e he => hcon e he) h1)
    obtain ⟨e, he, h3⟩ := h2
    have hnc : ¬ Countable C := fun h => by
      have : coin ℕ univ = 0 := by
        rw [← biUnion_of_singleton (univ : Set C), measure_biUnion_null_iff countable_univ]
        exact fun x _ => coin_singleton x
      simp at this
    have hnc2 : ¬ Countable (C × C) := fun h => hnc (Prod.fst_surjective (β := C)).countable
    let φ : (C × C) ≃ᵐ C := PolishSpace.measurableEquivOfNotCountable hnc2 hnc
    have h4 : (Ξ.map φ) ((fun e' : E => φ ((e' : C), c e')) '' {e' | r e' ⟨e, he⟩}) = 0 := by
      refine small ⟨e, he⟩ _ inferInstance _ fun e' _ => ?_
      rw [φ.map_apply]
      refine measure_mono_null ?_ (hS _ ⟨e', rfl⟩)
      intro x hx
      exact φ.injective hx
    rw [φ.map_apply] at h4
    refine measure_mono_null ?_ (measure_union_null (measure_union_null h4 (hS _ ⟨⟨e, he⟩, rfl⟩)) h3)
    rintro _ ⟨e', rfl⟩
    rcases trichotomous_of r e' ⟨e, he⟩ with h | h | h
    · exact Or.inl (Or.inl ⟨e', h, rfl⟩)
    · subst h; exact Or.inl (Or.inr rfl)
    · exact Or.inr (hc e' _ ⟨⟨e, he⟩, h, rfl⟩)
  · intro N hN
    by_contra hcon
    push Not at hcon
    exact hΘE (measure_mono_null (fun e he => hcon ((e : C), c ⟨e, he⟩) ⟨⟨e, he⟩, rfl⟩ : E ⊆ N) hN)
/-! ### Geometry -/

abbrev Z := ℕ × ℕ → Bool

noncomputable def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]
lemma sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]
lemma abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> simp [sgn]
lemma measurable_sgn : Measurable sgn := measurable_of_countable _

def par (t : C) (z : Z) (n : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => xor (par t z n i) (t i && z (n, i))

lemma par_congr {t t' : C} (z : Z) (n : ℕ) : ∀ j, (∀ i < j, t i = t' i) → par t z n j = par t' z n j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [par]
    rw [par_congr z n j (fun i hi => h i (by omega)), h j (by omega)]

lemma measurable_par (t : C) (n : ℕ) : ∀ j, Measurable fun z : Z => par t z n j
  | 0 => measurable_const
  | j + 1 => by
    have h1 := measurable_par t n j
    have h2 : Measurable fun z : Z => z (n, j) := measurable_pi_apply _
    exact (measurable_of_countable (fun p : Bool × Bool => xor p.1 (t j && p.2))).comp (h1.prodMk h2)

def flip (n i : ℕ) (z : Z) : Z := fun q => (if q = (n, i) then not else id) (z q)

lemma flip_mp (n i : ℕ) : MeasurePreserving (flip n i) (coin (ℕ × ℕ)) (coin (ℕ × ℕ)) := by
  have hm : ∀ q : ℕ × ℕ, Measurable (if q = (n, i) then not else id : Bool → Bool) :=
    fun q => measurable_of_countable _
  refine ⟨measurable_pi_lambda _ fun q => (hm q).comp (measurable_pi_apply q), ?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : ℕ × ℕ => b2) (f := fun q => if q = (n, i) then not else id) hm
  unfold coin flip
  rw [this]
  congr 1
  ext1 q
  split_ifs
  · ext A hA
    rw [Measure.map_apply (measurable_of_countable _) hA]
    simp only [b2, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply]
    congr 1
    rw [add_comm]
    rfl
  · exact Measure.map_id

lemma par_flip_ne (t : C) (z : Z) {n m : ℕ} (i : ℕ) (h : m ≠ n) : ∀ j, par t (flip n i z) m j = par t z m j
  | 0 => rfl
  | j + 1 => by simp [par, par_flip_ne t z i h j, flip, h]

lemma par_flip (t : C) (z : Z) (n i : ℕ) : ∀ j,
    par t (flip n i z) n j = xor (par t z n j) (t i && decide (i < j))
  | 0 => by simp [par]
  | j + 1 => by
    simp only [par, par_flip t z n i j]
    rcases lt_trichotomy i j with h | h | h
    · have h1 : j ≠ i := by omega
      have h2 : i < j + 1 := by omega
      simp [flip, h, h1, h2]
      cases par t z n j <;> cases t i <;> cases (t j && z (n, j)) <;> rfl
    · subst h
      simp [flip]
      cases par t z n i <;> cases t i <;> cases z (n, i) <;> rfl
    · have h1 : j ≠ i := by omega
      have h2 : ¬ i < j + 1 := by omega
      have h3 : ¬ i < j := by omega
      simp [flip, h1, h2, h3]

def Phi (k : ℕ → ℕ) (s : C × C) (z : Z) : C := fun n => xor (s.2 n) (par s.1 z n (k n))

lemma measurable_Phi (k : ℕ → ℕ) (s : C × C) : Measurable (Phi k s) :=
  measurable_pi_lambda _ fun n =>
    (measurable_of_countable (fun b : Bool => xor (s.2 n) b)).comp (measurable_par s.1 n (k n))

def KL (k : ℕ → ℕ) (m : ℕ) (s : C × C) : Set (C × Z) := {x | ∀ n < m, x.1 n = Phi k s x.2 n}
def K (k : ℕ → ℕ) (s : C × C) : Set (C × Z) := ⋂ m, KL k m s

lemma mem_K {k : ℕ → ℕ} {s : C × C} {x : C × Z} : x ∈ K k s ↔ x.1 = Phi k s x.2 := by
  simp only [K, KL, mem_iInter, mem_ofPred_eq]
  exact ⟨fun h => funext fun n => h (n + 1) n (by omega), fun h m n _ => by rw [h]⟩

lemma KL_meas (k : ℕ → ℕ) (m : ℕ) (s : C × C) : MeasurableSet (KL k m s) := by
  have : KL k m s = ⋂ n, ⋂ (_ : n < m), {x : C × Z | x.1 n = Phi k s x.2 n} := by
    ext x; simp [KL]
  rw [this]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_eq_fun (by fun_prop)
    ((measurable_pi_apply n).comp ((measurable_Phi k s).comp measurable_snd))

lemma K_meas (k : ℕ → ℕ) (s : C × C) : MeasurableSet (K k s) := MeasurableSet.iInter fun m => KL_meas k m s

lemma KL_anti (k : ℕ → ℕ) (s : C × C) : Antitone fun m => KL k m s :=
  fun _ _ h _ hx n hn => hx n (lt_of_lt_of_le hn h)

lemma ev_eq (x : C) (n : ℕ) : ∀ᶠ y in 𝓝 x, ∀ i < n, y i = x i := by
  have : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range n, y i = x i := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact ((continuous_apply i).tendsto x).eventually ((isOpen_discrete {x i}).mem_nhds rfl)
  simpa using this

lemma KL_lc (k : ℕ → ℕ) (m : ℕ) : IsLocallyConstant (KL k m) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨t, y⟩
  have h1 := (ev_eq t ((Finset.range m).sup k)).prod_nhds (ev_eq y m)
  filter_upwards [h1] with s hs
  ext x
  simp only [KL, mem_ofPred_eq]
  refine forall₂_congr fun n hn => ?_
  have : Phi k s x.2 n = Phi k (t, y) x.2 n := by
    simp only [Phi]
    rw [hs.2 n hn, par_congr x.2 n (k n) (fun i hi => hs.1 i (lt_of_lt_of_le hi
      (Finset.le_sup (f := k) (Finset.mem_range.2 hn))))]
  rw [this]

noncomputable def mu0 : Measure (C × Z) := (coin ℕ).prod (coin (ℕ × ℕ))
instance : IsProbabilityMeasure mu0 := by unfold mu0; infer_instance

noncomputable def sig (k : ℕ → ℕ) (s : C × C) : Measure (C × Z) :=
  (coin (ℕ × ℕ)).map fun z => (Phi k s z, z)

lemma sig_m (k : ℕ → ℕ) (s : C × C) : Measurable fun z => (Phi k s z, z) :=
  (measurable_Phi k s).prodMk measurable_id

instance (k : ℕ → ℕ) (s : C × C) : IsProbabilityMeasure (sig k s) :=
  Measure.isProbabilityMeasure_map (sig_m k s).aemeasurable

lemma sig_K (k : ℕ → ℕ) (s : C × C) : sig k s (K k s)ᶜ = 0 := by
  rw [sig, Measure.map_apply (sig_m k s) (K_meas k s).compl]
  convert measure_empty (μ := coin (ℕ × ℕ))
  ext z
  simp [mem_K]

lemma mu0_K (k : ℕ → ℕ) (s : C × C) : mu0 (K k s) = 0 := by
  rw [mu0, Measure.prod_apply_symm (K_meas k s)]
  convert lintegral_zero with z
  convert coin_singleton (Phi k s z) with w
  ext w
  simp [mem_K]

lemma indep (a b : C) (v : C) (k : ℕ → ℕ) (i : ℕ) (hab : a i ≠ b i) (s : Finset ℕ) :
    (∀ n ∈ s, i < k n) →
    coin (ℕ × ℕ) {z | ∀ n ∈ s, xor (par a z n (k n)) (par b z n (k n)) = v n} = 2⁻¹ ^ s.card := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert n s hn ih =>
    intro h
    have ih := ih fun m hm => h m (Finset.mem_insert_of_mem hm)
    set A : Set Z := {z | ∀ n ∈ s, xor (par a z n (k n)) (par b z n (k n)) = v n} with hA
    let g : Z → Bool := fun z => xor (par a z n (k n)) (par b z n (k n))
    have hgm : ∀ n, Measurable fun z => xor (par a z n (k n)) (par b z n (k n)) := fun n =>
      (measurable_of_countable (fun p : Bool × Bool => xor p.1 p.2)).comp
        ((measurable_par a n (k n)).prodMk (measurable_par b n (k n)))
    have hAm : MeasurableSet A := by
      have : A = ⋂ n ∈ s, {z | xor (par a z n (k n)) (par b z n (k n)) = v n} := by ext; simp [hA]
      rw [this]
      exact Finset.measurableSet_biInter _ fun n _ => hgm n (measurableSet_singleton _)
    have hB : MeasurableSet {z | g z = v n} := hgm n (measurableSet_singleton _)
    have e1 : {z : Z | ∀ m ∈ insert n s, xor (par a z m (k m)) (par b z m (k m)) = v m}
        = A ∩ {z | g z = v n} := by
      ext z; simp [hA, g, and_comm]
    rw [e1, Finset.card_insert_of_notMem hn, pow_succ, ← ih]
    have hpre : flip n i ⁻¹' (A ∩ {z | g z = v n}) = A \ {z | g z = v n} := by
      ext z
      have h1 : flip n i z ∈ A ↔ z ∈ A := by
        simp only [hA, mem_ofPred_eq]
        refine forall₂_congr fun m hm => ?_
        have : m ≠ n := fun h => hn (h ▸ hm)
        rw [par_flip_ne a z i this, par_flip_ne b z i this]
      have h2 : g (flip n i z) = !(g z) := by
        simp only [g, par_flip]
        have := h n (Finset.mem_insert_self _ _)
        simp only [this, decide_true, Bool.and_true]
        revert hab
        cases a i <;> cases b i <;> cases par a z n (k n) <;> cases par b z n (k n) <;> simp
      simp only [mem_preimage, mem_inter_iff, h1, mem_ofPred_eq, h2, Set.mem_sdiff]
      refine and_congr_right fun _ => ?_
      cases g z <;> cases v n <;> simp
    have h3 := (flip_mp n i).measure_preimage (hAm.inter hB).nullMeasurableSet
    rw [hpre] at h3
    have h4 := measure_inter_add_sdiff (μ := coin (ℕ × ℕ)) A hB
    rw [h3, ← two_mul] at h4
    rw [← h4, mul_comm 2, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

lemma sig_inter (k : ℕ → ℕ) (hk : ∀ n, n ≤ k n) (s a b : C × C) (hab : a ≠ b) :
    sig k s (K k a ∩ K k b) = 0 := by
  by_cases h : a.1 = b.1
  · convert measure_empty (μ := sig k s)
    ext x
    simp only [mem_inter_iff, mem_K, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    refine hab (Prod.ext h (funext fun n => ?_))
    have := congrFun (h1.symm.trans h2) n
    simpa [Phi, h] using this
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [sig, Measure.map_apply (sig_m k s) ((K_meas k a).inter (K_meas k b))]
    refine coin_null_of_le fun n => ?_
    have := indep a.1 b.1 (fun n => xor (a.2 n) (b.2 n)) k i hi (Finset.Ico (i + 1) (i + 1 + n))
      (fun m hm => by have := hk m; have := (Finset.mem_Ico.1 hm).1; omega)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    rw [← this]
    refine measure_mono ?_
    rintro z ⟨h1, h2⟩ m _
    have := congrFun ((mem_K.1 h1).symm.trans (mem_K.1 h2)) m
    simp only [Phi] at this
    revert this
    cases a.2 m <;> cases b.2 m <;> cases par a.1 z m (k m) <;> cases par b.1 z m (k m) <;> simp

/-! ### Maximal estimate -/

noncomputable def ep (k : ℕ → ℕ) (t : C) (j : ℕ) (x : C × Z) : ℝ := sgn (x.1 j) * sgn (par t x.2 j (k j))

noncomputable def chi (k : ℕ → ℕ) (A : Finset ℕ) (t : C) (x : C × Z) : ℝ := ∏ j ∈ A, ep k t j x

lemma ep_sq (k : ℕ → ℕ) (t : C) (j : ℕ) (x : C × Z) : ep k t j x * ep k t j x = 1 := by
  unfold ep
  calc _ = (sgn (x.1 j) * sgn (x.1 j)) * (sgn (par t x.2 j (k j)) * sgn (par t x.2 j (k j))) := by ring
    _ = 1 := by rw [sgn_sq, sgn_sq, one_mul]

lemma chi_sq (k : ℕ → ℕ) (A : Finset ℕ) (t : C) (x : C × Z) : chi k A t x * chi k A t x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => ep_sq k t j x

lemma abs_chi (k : ℕ → ℕ) (A : Finset ℕ) (t : C) (x : C × Z) : |chi k A t x| = 1 := by
  have h := chi_sq k A t x
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg (chi k A t x)]

lemma ep_meas (k : ℕ → ℕ) (t : C) (j : ℕ) : Measurable (ep k t j) :=
  (measurable_sgn.comp ((measurable_pi_apply j).comp measurable_fst)).mul
    (measurable_sgn.comp ((measurable_par t j (k j)).comp measurable_snd))

lemma chi_meas (k : ℕ → ℕ) (A : Finset ℕ) (t : C) : Measurable (chi k A t) := by
  unfold chi
  exact Finset.measurable_fun_prod _ fun j _ => ep_meas k t j

noncomputable def ind (V : Set (C × Z)) : C × Z → ℝ := V.indicator 1

lemma ind_meas {V : Set (C × Z)} (hV : MeasurableSet V) : Measurable (ind V) :=
  measurable_one.indicator hV
lemma ind_abs (V : Set (C × Z)) (x : C × Z) : |ind V x| ≤ 1 := by
  by_cases h : x ∈ V <;> simp [ind, h]
lemma ind_sq (V : Set (C × Z)) (x : C × Z) : ind V x * ind V x = ind V x := by
  by_cases h : x ∈ V <;> simp [ind, h]

lemma integrable_bdd {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall h)

noncomputable def aa (k : ℕ → ℕ) (V : Set (C × Z)) (A : Finset ℕ) (t : C) : ℝ :=
  ∫ x, ind V x * chi k A t x ∂mu0

lemma indchi_int (k : ℕ → ℕ) {V : Set (C × Z)} (hV : MeasurableSet V) (A : Finset ℕ) (t : C) :
    Integrable (fun x => ind V x * chi k A t x) mu0 :=
  integrable_bdd ((ind_meas hV).mul (chi_meas k A t)) 1 fun x => by
    rw [abs_mul, abs_chi, mul_one]; exact ind_abs V x

lemma chi_congr (k : ℕ → ℕ) (A : Finset ℕ) (M : ℕ) (hA : ∀ j ∈ A, k j ≤ M) {t t' : C}
    (h : ∀ i < M, t i = t' i) : chi k A t = chi k A t' := by
  ext x
  refine Finset.prod_congr rfl fun j hj => ?_
  unfold ep
  rw [par_congr x.2 j (k j) fun i hi => h i (lt_of_lt_of_le hi (hA j hj))]

lemma orth (k : ℕ → ℕ) (A : Finset ℕ) (m : ℕ) (hm : m ∈ A) (t t' : C) (i : ℕ) (hi : i < k m)
    (h : t i ≠ t' i) : ∫ x, chi k A t x * chi k A t' x ∂mu0 = 0 := by
  have hT : MeasurePreserving (Prod.map id (flip m i)) mu0 mu0 :=
    (MeasurePreserving.id (coin ℕ)).prod (flip_mp m i)
  have h1 : ∫ x, chi k A t (Prod.map id (flip m i) x) * chi k A t' (Prod.map id (flip m i) x) ∂mu0
      = ∫ x, chi k A t x * chi k A t' x ∂mu0 := by
    have hmeas : AEStronglyMeasurable (fun x => chi k A t x * chi k A t' x)
        (Measure.map (Prod.map id (flip m i)) mu0) :=
      ((chi_meas k A t).mul (chi_meas k A t')).aestronglyMeasurable
    have := integral_map hT.measurable.aemeasurable hmeas
    rw [hT.map_eq] at this
    exact this.symm
  have h2 : ∀ x : C × Z, chi k A t (Prod.map id (flip m i) x) * chi k A t' (Prod.map id (flip m i) x)
      = - (chi k A t x * chi k A t' x) := by
    intro x
    unfold chi
    rw [← Finset.mul_prod_erase A _ hm, ← Finset.mul_prod_erase A _ hm,
      ← Finset.mul_prod_erase A (fun j => ep k t j x) hm, ← Finset.mul_prod_erase A (fun j => ep k t' j x) hm]
    have h3 : ∀ s : C, ∏ j ∈ A.erase m, ep k s j (Prod.map id (flip m i) x) = ∏ j ∈ A.erase m, ep k s j x := by
      intro s
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [ep, Prod.map_fst, Prod.map_snd, id]
      rw [par_flip_ne s x.2 i (Finset.ne_of_mem_erase hj)]
    have h4 : ep k t m (Prod.map id (flip m i) x) * ep k t' m (Prod.map id (flip m i) x)
        = - (ep k t m x * ep k t' m x) := by
      simp only [ep, Prod.map_fst, Prod.map_snd, id, par_flip, hi, decide_true, Bool.and_true, sgn_xor]
      have : sgn (t i) * sgn (t' i) = -1 := by
        revert h; cases t i <;> cases t' i <;> simp [sgn]
      linear_combination (sgn (x.1 m) * sgn (par t x.2 m (k m)) * sgn (x.1 m) * sgn (par t' x.2 m (k m))) * this
    rw [h3, h3]
    linear_combination (∏ j ∈ A.erase m, ep k t j x) * (∏ j ∈ A.erase m, ep k t' j x) * h4
  simp only [h2, integral_neg] at h1
  linarith

def ext0 (M : ℕ) (p : Fin M → Bool) : C := fun i => if h : i < M then p ⟨i, h⟩ else false
def res (M : ℕ) (t : C) : Fin M → Bool := fun i => t i

lemma ext0_res (M : ℕ) (t : C) : ∀ i < M, ext0 M (res M t) i = t i := by
  intro i hi; simp [ext0, res, hi]

lemma bessel (k : ℕ → ℕ) {V : Set (C × Z)} (hV : MeasurableSet V) (A : Finset ℕ) (m : ℕ) (hm : m ∈ A) :
    ∑ p : Fin (k m) → Bool, aa k V A (ext0 (k m) p) ^ 2 ≤ ∫ x, ind V x ∂mu0 := by
  set c : (Fin (k m) → Bool) → ℝ := fun p => aa k V A (ext0 (k m) p) with hc
  let ch : (Fin (k m) → Bool) → C × Z → ℝ := fun p => chi k A (ext0 (k m) p)
  have hcc : ∀ p q, Integrable (fun x => ch p x * ch q x) mu0 := fun p q =>
    integrable_bdd ((chi_meas k A _).mul (chi_meas k A _)) 1 fun x => by
      rw [abs_mul, abs_chi, abs_chi, mul_one]
  have horth : ∀ p q, ∫ x, ch p x * ch q x ∂mu0 = if p = q then 1 else 0 := by
    intro p q
    split_ifs with h
    · subst h; simp [ch, chi_sq]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact orth k A m hm _ _ i i.2 (by simpa [ext0] using hi)
  have h0 : 0 ≤ ∫ x, (ind V x - ∑ p, c p * ch p x) * (ind V x - ∑ p, c p * ch p x) ∂mu0 :=
    integral_nonneg fun x => mul_self_nonneg _
  have h1 : ∀ x, (ind V x - ∑ p, c p * ch p x) * (ind V x - ∑ p, c p * ch p x)
      = ind V x - ∑ p, 2 * c p * (ind V x * ch p x) + ∑ p, ∑ q, c p * c q * (ch p x * ch q x) := by
    intro x
    have e1 : ∑ p, 2 * c p * (ind V x * ch p x) = 2 * ind V x * ∑ p, c p * ch p x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p, ∑ q, c p * c q * (ch p x * ch q x) = (∑ p, c p * ch p x) * ∑ p, c p * ch p x := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2]
    linear_combination ind_sq V x
  simp only [h1] at h0
  have i1 : Integrable (ind V) mu0 := integrable_bdd (ind_meas hV) 1 (ind_abs V)
  have i2 : ∀ p, Integrable (fun x => 2 * c p * (ind V x * ch p x)) mu0 := fun p =>
    (indchi_int k hV A _).const_mul _
  have i3 : ∀ p q, Integrable (fun x => c p * c q * (ch p x * ch q x)) mu0 := fun p q =>
    (hcc p q).const_mul _
  have i4 : Integrable (fun x => ind V x - ∑ p, 2 * c p * (ind V x * ch p x)) mu0 :=
    i1.sub (integrable_finsetSum _ fun p _ => i2 p)
  rw [integral_add i4
      (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => i3 p q),
    integral_sub i1 (integrable_finsetSum _ fun p _ => i2 p),
    integral_finsetSum _ (fun p _ => i2 p),
    integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => i3 p q)] at h0
  have e3 : ∀ p, ∫ x, 2 * c p * (ind V x * ch p x) ∂mu0 = 2 * c p ^ 2 := by
    intro p; rw [integral_const_mul]
    show 2 * c p * c p = _
    ring
  have e4 : ∀ p, ∫ x, ∑ q, c p * c q * (ch p x * ch q x) ∂mu0 = c p ^ 2 := by
    intro p
    rw [integral_finsetSum _ (fun q _ => i3 p q)]
    simp only [integral_const_mul, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp only [e3, e4, ← Finset.mul_sum] at h0
  linarith

lemma res_meas (M : ℕ) : Measurable (res M) := measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma aa_congr (k : ℕ → ℕ) (V : Set (C × Z)) (A : Finset ℕ) (M : ℕ) (hA : ∀ j ∈ A, k j ≤ M) (t : C) :
    aa k V A t = aa k V A (ext0 M (res M t)) := by
  unfold aa
  rw [chi_congr k A M hA fun i hi => (ext0_res M t i hi).symm]

lemma aa_meas (k : ℕ → ℕ) (V : Set (C × Z)) (A : Finset ℕ) : Measurable (aa k V A) := by
  have : aa k V A = (fun p => aa k V A (ext0 (A.sup k) p)) ∘ res (A.sup k) := by
    ext t; exact aa_congr k V A _ (fun j hj => Finset.le_sup hj) t
  rw [this]
  exact (measurable_of_countable _).comp (res_meas _)

lemma aa_le (k : ℕ → ℕ) {V : Set (C × Z)} (hV : MeasurableSet V) (A : Finset ℕ) (t : C) :
    |aa k V A t| ≤ ∫ x, ind V x ∂mu0 := by
  unfold aa
  refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  simp only [abs_mul, abs_chi, mul_one]
  by_cases h : x ∈ V <;> simp [ind, h]

lemma aa_L2 (k : ℕ → ℕ) (hk : Monotone k) {V : Set (C × Z)} (hV : MeasurableSet V) (A : Finset ℕ) (m : ℕ)
    (hm : m ∈ A) (hA : ∀ j ∈ A, j ≤ m) (Θ : Measure C) [IsFiniteMeasure Θ] (δ : ℝ) 
    (hδ : ∀ t : C, Θ.real {t' | ∀ i < k m, t' i = t i} ≤ δ) :
    ∫ t, aa k V A t ^ 2 ∂Θ ≤ δ * ∫ x, ind V x ∂mu0 := by
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans (hδ fun _ => false)
  have hA' : ∀ j ∈ A, k j ≤ k m := fun j hj => hk (hA j hj)
  have hs : ∀ p : Fin (k m) → Bool, MeasurableSet {t : C | res (k m) t = p} := fun p =>
    (res_meas _) (measurableSet_singleton p)
  have h1 : ∀ t, aa k V A t ^ 2 = ∑ p : Fin (k m) → Bool,
      ({t : C | res (k m) t = p}.indicator (fun _ => aa k V A (ext0 (k m) p) ^ 2)) t := by
    intro t
    rw [aa_congr k V A _ hA' t]
    simp only [indicator, mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [integral_congr_ae (Eventually.of_forall h1)]
  rw [integral_finsetSum _ fun p _ => (integrable_const _).indicator (hs p)]
  have h2 : ∀ p : Fin (k m) → Bool, ∫ t, ({t : C | res (k m) t = p}.indicator
      (fun _ => aa k V A (ext0 (k m) p) ^ 2)) t ∂Θ
      = Θ.real {t : C | res (k m) t = p} * aa k V A (ext0 (k m) p) ^ 2 := fun p => by
    rw [integral_indicator (hs p), setIntegral_const, smul_eq_mul]
  rw [Finset.sum_congr rfl fun p _ => h2 p]
  calc _ ≤ ∑ p : Fin (k m) → Bool, δ * aa k V A (ext0 (k m) p) ^ 2 := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine le_trans (measureReal_mono ?_) (hδ (ext0 (k m) p))
        rintro t rfl i hi
        exact (ext0_res (k m) t i hi).symm
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (bessel k hV A m hm) hδ0

lemma aa_L1 (k : ℕ → ℕ) (hk : Monotone k) {V : Set (C × Z)} (hV : MeasurableSet V) (A : Finset ℕ) (m : ℕ)
    (hm : m ∈ A) (hA : ∀ j ∈ A, j ≤ m) (Θ : Measure C) [IsFiniteMeasure Θ] 
    (hδ : ∀ t : C, Θ.real {t' | ∀ i < k m, t' i = t i} ≤ (1/16) ^ m) (ε : ℝ) (hε : 0 < ε)
    (hVε : ∫ x, ind V x ∂mu0 ≤ ε ^ 2) :
    ∫ t, |aa k V A t| ∂Θ ≤ (1/4) ^ m * ε * (1 + Θ.real univ) := by
  have h2 := aa_L2 k hk hV A m hm hA Θ _ hδ
  set c : ℝ := (1/4) ^ m * ε with hc
  have hc0 : 0 < c := by positivity
  have hI0 : 0 ≤ ∫ x, ind V x ∂mu0 := (abs_nonneg _).trans (aa_le k hV A fun _ => false)
  have i2 : Integrable (fun t => aa k V A t ^ 2) Θ :=
    integrable_bdd ((aa_meas k V A).pow_const 2) ((∫ x, ind V x ∂mu0) ^ 2) fun t => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (aa_le k hV A t) 2
  calc ∫ t, |aa k V A t| ∂Θ ≤ ∫ t, (c⁻¹ * aa k V A t ^ 2 + c) ∂Θ := by
        refine integral_mono ?_ ((i2.const_mul _).add (integrable_const _)) fun t => ?_
        · exact integrable_bdd (continuous_abs.measurable.comp (aa_meas k V A)) (∫ x, ind V x ∂mu0)
            fun t => by simpa using aa_le k hV A t
        · have : |aa k V A t| * c ≤ aa k V A t ^ 2 + c * c := by
            rw [← sq_abs]; nlinarith [sq_nonneg (|aa k V A t| - c), sq_nonneg (|aa k V A t|), sq_nonneg c]
          have h3 : c⁻¹ * aa k V A t ^ 2 + c = (aa k V A t ^ 2 + c * c) / c := by field_simp
          simp only [h3]
          rwa [le_div_iff₀ hc0]
    _ = c⁻¹ * ∫ t, aa k V A t ^ 2 ∂Θ + c * Θ.real univ := by
        rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, mul_comm c]
    _ ≤ c⁻¹ * ((1/16) ^ m * ε ^ 2) + c * Θ.real univ := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left hVε (by positivity))
    _ = c * (1 + Θ.real univ) := by
        have : ((1:ℝ)/16) ^ m * ε ^ 2 = c * c := by
          rw [hc, show (1:ℝ)/16 = (1/4) * (1/4) by norm_num, mul_pow]; ring
        rw [this, inv_mul_cancel_left₀ hc0.ne']; ring

lemma sum_L1 (k : ℕ → ℕ) (hk : Monotone k) {V : Set (C × Z)} (hV : MeasurableSet V) 
    (Θ : Measure C) [IsFiniteMeasure Θ] 
    (hδ : ∀ (m : ℕ) (t : C), Θ.real {t' | ∀ i < k m, t' i = t i} ≤ (1/16) ^ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hVε : ∫ x, ind V x ∂mu0 ≤ ε ^ 2) (n : ℕ) :
    ∑ A ∈ (Finset.range n).powerset, ∫ t, |aa k V A t| ∂Θ ≤ ε * (1 + Θ.real univ) * (3 - 2 * (1/2) ^ n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.powerset_empty, Finset.sum_singleton, pow_zero]
    calc _ ≤ ∫ t, ε ∂Θ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall fun t => ?_)
          exact (aa_le k hV ∅ t).trans (hVε.trans (by nlinarith))
      _ ≤ _ := by
          rw [integral_const, smul_eq_mul]
          nlinarith [measureReal_nonneg (μ := Θ) (s := univ)]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.sum_powerset_insert (by simp)]
    have h1 : ∑ A ∈ (Finset.range n).powerset, ∫ t, |aa k V (insert n A) t| ∂Θ
        ≤ ∑ A ∈ (Finset.range n).powerset, (1/4) ^ n * ε * (1 + Θ.real univ) := by
      refine Finset.sum_le_sum fun A hA => ?_
      refine aa_L1 k hk hV _ n (Finset.mem_insert_self _ _) (fun j hj => ?_) Θ (hδ n) ε hε hVε
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_rfl
      · exact (Finset.mem_range.1 (Finset.mem_powerset.1 hA hj)).le
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ((2 ^ n : ℕ) : ℝ) * ((1/4) ^ n * ε * (1 + Θ.real univ)) = ε * (1 + Θ.real univ) * (1/2) ^ n := by
      push_cast
      have : (2:ℝ) ^ n * (1/4) ^ n = (1/2) ^ n := by rw [← mul_pow]; norm_num
      rw [← this]; ring
    rw [h2] at h1
    calc _ ≤ _ := add_le_add ih h1
      _ = _ := by rw [pow_succ]; ring

lemma sgn_aux (a b c : Bool) : 1 + sgn b * (sgn a * sgn c) = if a = xor b c then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> simp [sgn] <;> norm_num

lemma dens_eq (k : ℕ → ℕ) (s : C × C) (n : ℕ) (x : C × Z) :
    ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x)
      = if ∀ j ∈ Finset.range n, x.1 j = Phi k s x.2 j then 2 ^ n else 0 := by
  have h : ∀ j, 1 + sgn (s.2 j) * ep k s.1 j x = if x.1 j = Phi k s x.2 j then 2 else 0 := by
    intro j
    exact sgn_aux _ _ _
  simp only [h]
  split_ifs with h1
  · rw [Finset.prod_congr rfl fun j hj => if_pos (h1 j hj)]; simp
  · push Not at h1
    obtain ⟨j, hj, h2⟩ := h1
    exact Finset.prod_eq_zero hj (if_neg h2)

lemma sig_level (k : ℕ → ℕ) (s : C × C) (n : ℕ) {V : Set (C × Z)} (hV : MeasurableSet V)
    (hVn : ∀ (w w' : C) (z : Z), (∀ i < n, w i = w' i) → (w, z) ∈ V → (w', z) ∈ V) :
    (sig k s).real V ≤ ∑ A ∈ (Finset.range n).powerset, |aa k V A s.1| := by
  have hdm : Measurable fun x => ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x) :=
    Finset.measurable_fun_prod _ fun j _ => ((ep_meas k s.1 j).const_mul _).const_add _
  have hint : Integrable (fun x => ind V x * ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x)) mu0 := by
    refine integrable_bdd ((ind_meas hV).mul hdm) (2 ^ n) fun x => ?_
    rw [abs_mul, dens_eq]
    have h1 := ind_abs V x
    have h2 : |(if ∀ j ∈ Finset.range n, x.1 j = Phi k s x.2 j then (2:ℝ) ^ n else 0)| ≤ 2 ^ n := by
      split_ifs <;> simp
    calc _ ≤ 1 * (2:ℝ) ^ n := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have e1 : ∫ x, ind V x * ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x) ∂mu0 = (sig k s).real V := by
    have h1 : (sig k s).real V = ∫ z, ind V (Phi k s z, z) ∂(coin (ℕ × ℕ)) := by
      rw [← integral_indicator_one hV, sig,
        integral_map (sig_m k s).aemeasurable ((measurable_one.indicator hV).aestronglyMeasurable)]
      rfl
    rw [h1]
    unfold mu0 at hint ⊢
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h2 : ∀ w : C, ind V (w, z) * ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j (w, z))
        = ({w : C | ∀ j ∈ Finset.range n, w j = Phi k s z j}.indicator
          fun _ => ind V (Phi k s z, z) * 2 ^ n) w := by
      intro w
      rw [dens_eq]
      by_cases h : ∀ j ∈ Finset.range n, w j = Phi k s z j
      · rw [if_pos h, indicator_of_mem (by exact h)]
        congr 1
        have h' : ∀ i < n, w i = Phi k s z i := fun i hi => h i (Finset.mem_range.2 hi)
        have : (w, z) ∈ V ↔ (Phi k s z, z) ∈ V :=
          ⟨hVn _ _ _ h', hVn _ _ _ fun i hi => (h' i hi).symm⟩
        by_cases h3 : (w, z) ∈ V
        · simp [ind, h3, this.1 h3]
        · have h4 : (Phi k s z, z) ∉ V := fun h4 => h3 (this.2 h4)
          simp [ind, h3, h4]
      · rw [if_neg h, indicator_of_notMem (by exact h), mul_zero]
    have hcm : MeasurableSet {w : C | ∀ j ∈ Finset.range n, w j = Phi k s z j} := by
      have : {w : C | ∀ j ∈ Finset.range n, w j = Phi k s z j}
          = ⋂ j ∈ Finset.range n, {w : C | w j = Phi k s z j} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => (measurable_pi_apply j) (measurableSet_singleton _)
    simp only [h2]
    rw [integral_indicator hcm, setIntegral_const, Measure.real, coin_cyl, Finset.card_range, smul_eq_mul]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have : ((2:ℝ)⁻¹) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (ind V (Phi k s z, z)) * this
  have e2 : ∫ x, ind V x * ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x) ∂mu0
      = ∑ A ∈ (Finset.range n).powerset, (∏ j ∈ A, sgn (s.2 j)) * aa k V A s.1 := by
    have h1 : ∀ x, ind V x * ∏ j ∈ Finset.range n, (1 + sgn (s.2 j) * ep k s.1 j x)
        = ∑ A ∈ (Finset.range n).powerset, (∏ j ∈ A, sgn (s.2 j)) * (ind V x * chi k A s.1 x) := by
      intro x
      rw [Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.prod_mul_distrib]; unfold chi; ring
    simp only [h1]
    rw [integral_finsetSum _ fun A _ => (indchi_int k hV A s.1).const_mul _]
    exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _
  rw [← e1, e2]
  refine Finset.sum_le_sum fun A _ => (le_abs_self _).trans ?_
  rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one fun j _ => abs_sgn _, one_mul]

lemma small_cyl (Θ : Measure C) [IsFiniteMeasure Θ] (h : ∀ x, Θ {x} = 0) :
    ∃ k : ℕ → ℕ, Monotone k ∧ (∀ n, n ≤ k n) ∧
      ∀ (m : ℕ) (t : C), Θ.real {t' | ∀ i < k m, t' i = t i} ≤ (1/16) ^ m := by
  have h1 : ∀ m : ℕ, ∃ M : ℕ, ∀ t : C, Θ.real {t' | ∀ i < M, t' i = t i} ≤ (1/16) ^ m := by
    intro m
    by_contra hcon
    push Not at hcon
    let L : ℕ → C → Set C := fun M t => {t' | ∀ i < M, t' i = t i}
    have := (compact_ex L ?_ ?_ ?_ univ isClosed_univ Θ (ENNReal.ofReal ((1/16) ^ m))).2 ?_
    · obtain ⟨t, _, ht⟩ := this
      have h2 : (⋂ k, L k t) = {t} := by
        ext x
        simp only [L, mem_iInter, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h => funext fun n => h (n + 1) n (by omega), fun h _ _ _ => by rw [h]⟩
      rw [h2, h t] at ht
      have : (0:ℝ) < (1/16) ^ m := by positivity
      simp at ht
    · intro M
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      filter_upwards [ev_eq t M] with s hs
      ext x
      simp only [L, mem_ofPred_eq]
      exact forall₂_congr fun i hi => by rw [hs i hi]
    · intro M t
      have : L M t = ⋂ i, ⋂ (_ : i < M), {t' : C | t' i = t i} := by ext; simp [L]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply i) (measurableSet_singleton _)
    · intro t a b hab x hx i hi
      exact hx i (lt_of_lt_of_le hi hab)
    · intro M
      obtain ⟨t, ht⟩ := hcon M
      refine ⟨t, mem_univ _, ?_⟩
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 ht.le
  choose M hM using h1
  refine ⟨fun m => m + (Finset.range (m + 1)).sup M, ?_, fun n => Nat.le_add_right _ _, ?_⟩
  · intro a b hab
    exact add_le_add hab (Finset.sup_mono (Finset.range_mono (by omega)))
  · intro m t
    refine le_trans (measureReal_mono ?_) (hM m t)
    intro x hx i hi
    refine hx i (lt_of_lt_of_le hi (le_trans ?_ (Nat.le_add_left _ _)))
    exact Finset.le_sup (f := M) (Finset.mem_range.2 (by omega))

def Vl (n : ℕ) (U : Set (C × Z)) : Set (C × Z) :=
  {x | ∃ O : Set Z, IsOpen O ∧ x.2 ∈ O ∧ ∀ w' : C, (∀ i < n, w' i = x.1 i) → ∀ z' ∈ O, (w', z') ∈ U}

lemma Vl_open (n : ℕ) (U : Set (C × Z)) : IsOpen (Vl n U) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨w, z⟩ ⟨O, hO, hz, h⟩
  filter_upwards [(ev_eq w n).prod_nhds (hO.mem_nhds hz)] with x hx
  exact ⟨O, hO, hx.2, fun w' hw' => h w' fun i hi => (hw' i hi).trans (hx.1 i hi)⟩

lemma Vl_sub (n : ℕ) (U : Set (C × Z)) : Vl n U ⊆ U := by
  rintro ⟨w, z⟩ ⟨O, _, hz, h⟩; exact h w (fun _ _ => rfl) z hz

lemma Vl_mono (U : Set (C × Z)) : Monotone fun n => Vl n U := by
  rintro a b hab x ⟨O, hO, hz, h⟩
  exact ⟨O, hO, hz, fun w' hw' => h w' fun i hi => hw' i (lt_of_lt_of_le hi hab)⟩

lemma Vl_union (U : Set (C × Z)) (hU : IsOpen U) : ⋃ n, Vl n U = U := by
  refine Subset.antisymm (iUnion_subset fun n => Vl_sub n U) ?_
  rintro ⟨w, z⟩ hx
  obtain ⟨u, v, hu, hv, hw, hz, huv⟩ := isOpen_prod_iff.1 hU w z hx
  obtain ⟨I, u', h1, h2⟩ := isOpen_pi_iff.1 hu w hw
  refine mem_iUnion.2 ⟨I.sup id + 1, v, hv, hz, fun w' hw' z' hz' => huv ⟨h2 ?_, hz'⟩⟩
  intro i hi
  have : w' i = w i := hw' i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  show w' i ∈ u' i
  rw [this]; exact (h1 i hi).2

lemma ind_int {V : Set (C × Z)} (hV : MeasurableSet V) : ∫ x, ind V x ∂mu0 = mu0.real V :=
  integral_indicator_one hV

theorem maxi (Θ : Measure C) [IsFiniteMeasure Θ] (k : ℕ → ℕ) (hk : Monotone k)
    (hδ : ∀ (m : ℕ) (t : C), Θ.real {t' | ∀ i < k m, t' i = t i} ≤ (1/16) ^ m)
    (N : Set (C × Z)) (hN : mu0 N = 0) : ∀ᵐ t ∂Θ, ∀ y, sig k (t, y) N = 0 := by
  have key : ∀ q : ℕ, ∃ L : C → ℝ≥0∞, Measurable L ∧ (∀ t y, sig k (t, y) N ≤ L t) ∧
      ∫⁻ t, L t ∂Θ ≤ ENNReal.ofReal ((1/2) ^ q * (3 * (1 + Θ.real univ))) := by
    intro q
    set ε : ℝ := (1/2) ^ q with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨U, hNU, hUo, hU⟩ := N.exists_isOpen_lt_of_lt (μ := mu0) (ENNReal.ofReal (ε ^ 2))
      (by rw [hN]; exact ENNReal.ofReal_pos.2 (by positivity))
    have hVm : ∀ n, MeasurableSet (Vl n U) := fun n => (Vl_open n U).measurableSet
    have hVε : ∀ n, ∫ x, ind (Vl n U) x ∂mu0 ≤ ε ^ 2 := fun n => by
      rw [ind_int (hVm n)]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono (Vl_sub n U)).trans hU.le)
    let H : ℕ → C → ℝ≥0∞ := fun n t =>
      ENNReal.ofReal (∑ A ∈ (Finset.range n).powerset, |aa k (Vl n U) A t|)
    have hHm : ∀ n, Measurable (H n) := fun n => by
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ fun A _ => ?_)
      exact continuous_abs.measurable.comp (aa_meas k _ A)
    refine ⟨fun t => liminf (fun n => H n t) atTop, Measurable.liminf hHm, ?_, ?_⟩
    · intro t y
      refine (measure_mono hNU).trans ?_
      rw [← Vl_union U hUo, (Vl_mono U).measure_iUnion]
      refine iSup_le fun n => ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      refine (measure_mono (Vl_mono U hm)).trans ?_
      have h1 := sig_level k (t, y) m (hVm m) (by
        rintro w w' z hw ⟨O, hO, hz, h⟩
        exact ⟨O, hO, hz, fun v hv => h v fun i hi => (hv i hi).trans (hw i hi).symm⟩)
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 h1
    · refine (lintegral_liminf_le hHm).trans ?_
      refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨n, hn⟩ := hb.exists
      refine hn.trans ?_
      have hi : ∀ A, Integrable (fun t => |aa k (Vl n U) A t|) Θ := fun A =>
        integrable_bdd (continuous_abs.measurable.comp (aa_meas k _ A)) (∫ x, ind (Vl n U) x ∂mu0)
          fun t => by simpa using aa_le k (hVm n) A t
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun A _ => hi A)
        (Eventually.of_forall fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _),
        integral_finsetSum _ fun A _ => hi A]
      refine ENNReal.ofReal_le_ofReal ((sum_L1 k hk (hVm n) Θ hδ ε hε0 hε1 (hVε n) n).trans ?_)
      have h1 : 0 ≤ ε * (1 + Θ.real univ) := by positivity
      have h2 : (0:ℝ) ≤ (1/2) ^ n := by positivity
      nlinarith [mul_nonneg h1 h2]
  choose L hLm hL hLi using key
  have h0 : ∫⁻ t, ⨅ q, L q t ∂Θ = 0 := by
    have h1 : ∀ q : ℕ, ∫⁻ t, ⨅ q, L q t ∂Θ ≤ ENNReal.ofReal ((1/2) ^ q * (3 * (1 + Θ.real univ))) := fun q =>
      (lintegral_mono fun t => iInf_le _ q).trans (hLi q)
    have h2 : Tendsto (fun q : ℕ => ENNReal.ofReal ((1/2) ^ q * (3 * (1 + Θ.real univ)))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_const
        (3 * (1 + Θ.real univ))
      rw [zero_mul] at this
      simpa using ENNReal.tendsto_ofReal this
    exact le_antisymm (ge_of_tendsto' h2 h1) bot_le
  rw [lintegral_eq_zero_iff (Measurable.iInf hLm)] at h0
  filter_upwards [h0] with t ht y
  refine le_antisymm ?_ bot_le
  exact (le_iInf fun q => hL q t y).trans ht.le

/-! ### The counterexample -/

abbrev XX := C × Z

instance : PolishSpace XX := by
  letI := TopologicalSpace.metrizableSpaceMetric XX
  infer_instance

def II (k : ℕ → ℕ) : Set (Measure XX) :=
  {μ | IsFiniteMeasure μ ∧ ∀ a b : C × C, a ≠ b → μ (K k a ∩ K k b) = 0}

lemma pos_iff (a : ℝ≥0∞) : a ≠ 0 ↔ ∃ j : ℕ, ((j : ℝ≥0∞) + 1)⁻¹ ≤ a := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    refine ⟨n, le_trans (ENNReal.inv_le_inv.2 ?_) hn.le⟩
    exact le_self_add
  · rintro ⟨j, hj⟩ rfl
    simp at hj

lemma II_meas (k : ℕ → ℕ) : MeasurableSet (II k) := by
  let Em : ℕ → Set ((C × C) × (C × C)) := fun m => {p | p.1.1 m ≠ p.2.1 m ∨ p.1.2 m ≠ p.2.2 m}
  have hEm : ∀ m, IsClosed (Em m) := fun m => by
    have h1 : IsClosed {q : Bool × Bool × Bool × Bool | q.1 ≠ q.2.1 ∨ q.2.2.1 ≠ q.2.2.2} := isClosed_discrete _
    exact h1.preimage (f := fun p : (C × C) × (C × C) => (p.1.1 m, p.2.1 m, p.1.2 m, p.2.2 m)) (by fun_prop)
  let LL : ℕ → (C × C) × (C × C) → Set XX := fun l p => KL k l p.1 ∩ KL k l p.2
  have hLc : ∀ l, IsLocallyConstant (LL l) := fun l => by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨a, b⟩
    filter_upwards [((KL_lc k l).eventually_eq a).prod_nhds ((KL_lc k l).eventually_eq b)] with p hp
    simp only [LL, hp.1, hp.2]
  have hLm : ∀ l p, MeasurableSet (LL l p) := fun l p => (KL_meas k l _).inter (KL_meas k l _)
  have hLa : ∀ p, Antitone fun l => LL l p := fun p a b hab =>
    inter_subset_inter (KL_anti k p.1 hab) (KL_anti k p.2 hab)
  have hLi : ∀ p, ⋂ l, LL l p = K k p.1 ∩ K k p.2 := fun p => by
    simp only [LL, K]; exact iInter_inter_distrib _ _
  have e : II k = {μ | μ univ < ⊤} \ ⋃ m, ⋃ j : ℕ, ⋂ l, {μ : Measure XX | ∃ p ∈ Em m, ((j : ℝ≥0∞) + 1)⁻¹ ≤ μ (LL l p)} := by
    ext μ
    simp only [II, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, mem_iInter, not_exists]
    constructor
    · rintro ⟨hf, h⟩
      refine ⟨hf.1, fun m j hcon => ?_⟩
      obtain ⟨p, hp, h1⟩ := (compact_ex LL hLc hLm hLa (Em m) (hEm m) μ _).2 hcon
      rw [hLi, h p.1 p.2 (fun hab => by simp [Em, hab] at hp)] at h1
      simp at h1
    · rintro ⟨hf, h⟩
      have hf : IsFiniteMeasure μ := ⟨hf⟩
      refine ⟨hf, fun a b hab => ?_⟩
      by_contra h1
      obtain ⟨j, hj⟩ := (pos_iff _).1 h1
      have : ∃ m, (a, b) ∈ Em m := by
        by_contra hcon
        push Not at hcon
        simp only [Em, mem_ofPred_eq, not_or, not_not] at hcon
        exact hab (Prod.ext (funext fun m => (hcon m).1) (funext fun m => (hcon m).2))
      obtain ⟨m, hm⟩ := this
      exact h m j ((compact_ex LL hLc hLm hLa (Em m) (hEm m) μ _).1 ⟨(a, b), hm, by rw [hLi]; exact hj⟩)
  rw [e]
  refine (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const).diff ?_
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun l =>
    meas_ex (LL l) (hLc l) (hLm l) _ _

def CC (k : ℕ → ℕ) (S : Set (C × C)) (μ : Measure XX) : Set (C × C) := {s | s ∈ S ∧ μ (K k s) ≠ 0}
def GG (k : ℕ → ℕ) (S : Set (C × C)) (μ : Measure XX) : Set XX := ⋃ s ∈ CC k S μ, K k s
noncomputable def ff (k : ℕ → ℕ) (S : Set (C × C)) (μ : Measure XX) : XX → ℝ := (GG k S μ).indicator 1

lemma CC_countable {k : ℕ → ℕ} (S : Set (C × C)) {μ : Measure XX} (hμ : μ ∈ II k) : (CC k S μ).Countable := by
  have := hμ.1
  have h := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ) (As := fun s : C × C => K k s)
    (fun s => (K_meas k s).nullMeasurableSet) (fun a b hab => hμ.2 a b hab)
  exact h.mono fun s hs => pos_iff_ne_zero.2 hs.2

lemma P_finite {k : ℕ → ℕ} {μ : Measure XX} (hμ : μ ∈ II k) (j : ℕ) :
    {s : C × C | ((j : ℝ≥0∞) + 1)⁻¹ ≤ μ (K k s)}.Finite := by
  have := hμ.1
  exact Measure.finite_const_le_meas_of_disjoint_iUnion₀ μ (As := fun s : C × C => K k s)
    (by simp [ENNReal.inv_pos, ENNReal.add_eq_top])
    (fun s => (K_meas k s).nullMeasurableSet) (fun a b hab => hμ.2 a b hab) (measure_ne_top _ _)

lemma GG_meas {k : ℕ → ℕ} (S : Set (C × C)) {μ : Measure XX} (hμ : μ ∈ II k) : MeasurableSet (GG k S μ) :=
  MeasurableSet.biUnion (CC_countable S hμ) fun s _ => K_meas k s

lemma ff_eq {k : ℕ → ℕ} (S : Set (C × C)) {τ ν : Measure XX} (hτ : τ ∈ II k) (hν : ν ∈ II k)
    (h : ∀ s ∈ S, ν (K k s) = 0 → τ (K k s) = 0) : ff k S τ =ᵐ[τ] ff k S ν := by
  have hsub : GG k S τ ⊆ GG k S ν := by
    refine biUnion_subset_biUnion_left ?_
    exact fun s hs => ⟨hs.1, fun h1 => hs.2 (h s hs.1 h1)⟩
  have h0 : τ (⋃ s ∈ CC k S ν \ CC k S τ, K k s) = 0 := by
    rw [measure_biUnion_null_iff ((CC_countable S hν).mono sdiff_subset)]
    rintro s ⟨hs, hs'⟩
    by_contra h1
    exact hs' ⟨hs.1, h1⟩
  have h1 : ∀ᵐ x ∂τ, x ∉ ⋃ s ∈ CC k S ν \ CC k S τ, K k s := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with x hx
  have : x ∈ GG k S τ ↔ x ∈ GG k S ν := by
    refine ⟨fun h => hsub h, fun h2 => ?_⟩
    simp only [GG, mem_iUnion, exists_prop] at h2 hx ⊢
    obtain ⟨s, hs, hxs⟩ := h2
    by_cases h3 : s ∈ CC k S τ
    · exact ⟨s, h3, hxs⟩
    · exact absurd ⟨s, ⟨hs, h3⟩, hxs⟩ hx
  unfold ff
  by_cases h4 : x ∈ GG k S ν
  · rw [indicator_of_mem h4, indicator_of_mem (this.2 h4)]
  · rw [indicator_of_notMem h4, indicator_of_notMem fun h => h4 (this.1 h)]

def Cyl (M : ℕ) (q : (Fin M → Bool) × (Fin M → Bool)) : Set (C × C) := {s | res M s.1 = q.1 ∧ res M s.2 = q.2}

lemma res_cont (M : ℕ) : Continuous (res M) := continuous_pi fun i => continuous_apply _

lemma Cyl_closed (M : ℕ) (q : (Fin M → Bool) × (Fin M → Bool)) : IsClosed (Cyl M q) :=
  (isClosed_eq ((res_cont M).comp continuous_fst) continuous_const).inter
    (isClosed_eq ((res_cont M).comp continuous_snd) continuous_const)

/-- The main measurable-selection step. -/
lemma select {k : ℕ → ℕ} {S : Set (C × C)}
    (hS : ∀ Ξ : Measure (C × C), IsFiniteMeasure Ξ → (∀ s ∈ S, Ξ {s} = 0) → Ξ S = 0)
    (lam : Measure ℝ) [IsFiniteMeasure lam] (τ : ℝ → Measure XX) (hτ : Measurable τ)
    (hτI : ∀ᵐ u ∂lam, τ u ∈ II k) (D : Set (C × C)) (hD : D.Countable)
    (h0 : ∀ s ∈ S, s ∉ D → ∀ᵐ u ∂lam, τ u (K k s) = 0) :
    ∀ᵐ u ∂lam, ∀ s ∈ S, s ∉ D → τ u (K k s) = 0 := by
  let W : ℕ → Set (C × C) → Set ℝ := fun j E =>
    ⋂ l, {u | ∃ s ∈ E, ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (KL k l s)}
  have hW : ∀ j E, MeasurableSet (W j E) := fun j E => MeasurableSet.iInter fun l =>
    hτ (meas_ex (KL k l) (KL_lc k l) (KL_meas k l) E _)
  have hWi : ∀ j E, IsClosed E → ∀ u, τ u ∈ II k → (u ∈ W j E ↔ ∃ s ∈ E, ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (K k s)) := by
    intro j E hE u hu
    have := hu.1
    simp only [W, mem_iInter]
    exact (compact_ex (KL k) (KL_lc k) (KL_meas k) (KL_anti k) E hE (τ u) _).symm
  classical
  let h : ℕ → Set (C × C) → ℝ → C × C := fun j E u =>
    (fun n => decide (u ∈ W j (E ∩ {s | s.1 n = true})), fun n => decide (u ∈ W j (E ∩ {s | s.2 n = true})))
  have hh : ∀ j E, Measurable (h j E) := fun j E => by
    refine Measurable.prodMk ?_ ?_ <;>
    · refine measurable_pi_lambda _ fun n => ?_
      exact (Measurable.of_discrete (f := fun p : Prop => decide p)).comp (measurableSet_setOf.1 (hW _ _))
  let B : ℕ → Set (C × C) → Set ℝ := fun j E => ⋂ l, {u | ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (KL k l (h j E u))}
  have hB : ∀ j E, MeasurableSet (B j E) := fun j E => by
    refine MeasurableSet.iInter fun l => ?_
    have : {u | ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (KL k l (h j E u))}
        = ⋃ A ∈ range (KL k l), (h j E ⁻¹' (KL k l ⁻¹' {A})) ∩ {u | ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u A} := by
      ext u
      simp
    rw [this]
    refine MeasurableSet.biUnion (KL_lc k l).range_finite.countable ?_
    rintro _ ⟨s, rfl⟩
    refine (hh j E ((KL_lc k l) {KL k l s}).measurableSet).inter ?_
    exact measurableSet_le measurable_const ((Measure.measurable_coe (KL_meas k l s)).comp hτ)
  have hBi : ∀ j E u, τ u ∈ II k → (u ∈ B j E ↔ ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (K k (h j E u))) := by
    intro j E u hu
    have := hu.1
    simp only [B, mem_iInter, mem_ofPred_eq]
    have := compact_ex (KL k) (KL_lc k) (KL_meas k) (KL_anti k) {h j E u} isClosed_singleton (τ u) ((j : ℝ≥0∞) + 1)⁻¹
    simp only [mem_singleton_iff, exists_eq_left] at this
    exact this.symm
  have key : ∀ j E, ∀ᵐ u ∂lam, ¬ (u ∈ B j E ∧ h j E u ∈ S ∧ h j E u ∉ D) := by
    intro j E
    set B' := B j E ∩ (h j E ⁻¹' D)ᶜ with hB'
    have hB'm : MeasurableSet B' := (hB j E).inter ((hh j E) hD.measurableSet).compl
    have h1 : ((lam.restrict B').map (h j E)) S = 0 := by
      refine hS _ inferInstance fun s hs => ?_
      rw [Measure.map_apply (hh j E) (measurableSet_singleton s), Measure.restrict_apply' hB'm]
      by_cases hsD : s ∈ D
      · convert measure_empty (μ := lam)
        ext u
        simp only [hB', mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, _, h2⟩
        exact h2 hsD
      · rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [h0 s hs hsD, hτI] with u hu huI
        rintro ⟨h2, h3, _⟩
        rw [hBi j E u huI, show h j E u = s from h2, hu] at h3
        simp at h3
    have h2 := le_antisymm ((Measure.le_map_apply (hh j E).aemeasurable S).trans h1.le) bot_le
    rw [Measure.restrict_apply' hB'm] at h2
    have h3 := measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [h3] with u hu
    rintro ⟨h4, h5, h6⟩
    exact hu ⟨h5, h4, h6⟩
  have key2 : ∀ᵐ u ∂lam, ∀ (j M : ℕ) (q : (Fin M → Bool) × (Fin M → Bool)),
      ¬ (u ∈ B j (Cyl M q) ∧ h j (Cyl M q) u ∈ S ∧ h j (Cyl M q) u ∉ D) := by
    simp only [ae_all_iff]
    exact fun j M q => key j _
  filter_upwards [key2, hτI] with u hu huI s hs hsD
  by_contra hne
  obtain ⟨j, hj⟩ := (pos_iff _).1 hne
  have hfin := P_finite huI j
  set P := {s : C × C | ((j : ℝ≥0∞) + 1)⁻¹ ≤ τ u (K k s)} with hP
  have hsep : ∀ s' : C × C, ∃ M : ℕ, s' ≠ s → ¬ s' ∈ Cyl M (res M s.1, res M s.2) := by
    intro s'
    by_cases hss : s' = s
    · exact ⟨0, fun h => absurd hss h⟩
    · by_contra hcon
      push Not at hcon
      refine hss (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
      · exact congrFun (hcon (n + 1)).2.1 ⟨n, by omega⟩
      · exact congrFun (hcon (n + 1)).2.2 ⟨n, by omega⟩
  choose g hg using hsep
  obtain ⟨M, hM⟩ := (hfin.image g).bddAbove
  set E := Cyl M (res M s.1, res M s.2) with hE
  have huniq : ∀ s' ∈ E, s' ∈ P → s' = s := by
    intro s' h1 h2
    by_contra h3
    refine hg s' h3 ?_
    have h4 : g s' ≤ M := hM ⟨s', h2, rfl⟩
    exact ⟨funext fun i => congrFun h1.1 ⟨i, lt_of_lt_of_le i.2 h4⟩,
      funext fun i => congrFun h1.2 ⟨i, lt_of_lt_of_le i.2 h4⟩⟩
  have hsE : s ∈ E := ⟨rfl, rfl⟩
  have hEc : IsClosed E := Cyl_closed _ _
  have hhu : h j E u = s := by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · have hc : IsClosed (E ∩ {s | s.1 n = true}) :=
        hEc.inter (isClosed_eq ((continuous_apply n).comp continuous_fst) continuous_const)
      have := hWi j _ hc u huI
      show decide (u ∈ W j (E ∩ {s | s.1 n = true})) = s.1 n
      rw [Bool.eq_iff_iff, decide_eq_true_eq, this]
      constructor
      · rintro ⟨s', ⟨h1, h2⟩, h3⟩
        rw [← huniq s' h1 h3]; exact h2
      · exact fun h1 => ⟨s, ⟨hsE, h1⟩, hj⟩
    · have hc : IsClosed (E ∩ {s | s.2 n = true}) :=
        hEc.inter (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const)
      have := hWi j _ hc u huI
      show decide (u ∈ W j (E ∩ {s | s.2 n = true})) = s.2 n
      rw [Bool.eq_iff_iff, decide_eq_true_eq, this]
      constructor
      · rintro ⟨s', ⟨h1, h2⟩, h3⟩
        rw [← huniq s' h1 h3]; exact h2
      · exact fun h1 => ⟨s, ⟨hsE, h1⟩, hj⟩
  refine hu j M (res M s.1, res M s.2) ?_
  rw [← hE, hBi j E u huI, hhu]
  exact ⟨hj, hs, hsD⟩

lemma sig_mem {k : ℕ → ℕ} (hk : ∀ n, n ≤ k n) (s : C × C) : sig k s ∈ II k :=
  ⟨inferInstance, fun a b hab => sig_inter k hk s a b hab⟩

lemma mu0_mem (k : ℕ → ℕ) : mu0 ∈ II k :=
  ⟨inferInstance, fun a b _ => measure_mono_null inter_subset_left (mu0_K k a)⟩

lemma eval_eq : S_mo_196134.measureEvalSigmaAlgebra XX = (inferInstance : MeasurableSpace (Measure XX)) := by
  unfold S_mo_196134.measureEvalSigmaAlgebra
  have : (inferInstance : MeasurableSpace ℝ≥0∞) = borel ℝ≥0∞ := BorelSpace.measurable_eq
  rfl

lemma bary_mem {k : ℕ → ℕ} (τ : ℝ → Measure XX) (ν : Measure XX)
    (hτI : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ II k)
    (hfin : (∫⁻ t in Icc (0 : ℝ) 1, τ t univ) < ⊤) (hb : S_mo_196134.IsBarycenter τ ν) : ν ∈ II k := by
  refine ⟨⟨by rw [hb univ MeasurableSet.univ]; exact hfin⟩, fun a b hab => ?_⟩
  rw [hb _ ((K_meas k a).inter (K_meas k b))]
  rw [setLIntegral_congr_fun measurableSet_Icc fun t ht => (hτI t ht).2 a b hab]
  simp

end OMA.P196134

open OMA.P196134 MeasureTheory Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196134.main) := by
  intro H
  obtain ⟨Θ, S, hΘ, hΘ1, hS, hS2⟩ := grz
  obtain ⟨k, hk, hk2, hδ⟩ := small_cyl Θ hΘ1
  obtain ⟨F, -, hF⟩ := H XX (II k) (ff k S) (fun μ hμ => hμ.1) (by rw [eval_eq]; exact II_meas k)
    (fun μ hμ ν hν hac => ⟨hν, fun a b hab => hac (hμ.2 a b hab)⟩)
    (fun τ ν _ hτI hfin hb => bary_mem τ ν hτI hfin hb)
    (fun μ hμ => measurable_one.indicator (GG_meas S hμ))
    (fun μ hμ ν hν hac => ff_eq S hν hμ fun s _ h => hac h)
    (by
      intro τ ν hτm hτI hfin hb
      rw [eval_eq] at hτm
      have hν := bary_mem τ ν hτI hfin hb
      refine ⟨ff k S ν, measurable_one.indicator (GG_meas S hν), Filter.EventuallyEq.rfl, ?_⟩
      have hτI' : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), τ t ∈ II k :=
        (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hτI)
      have h1 := select hS (volume.restrict (Icc (0 : ℝ) 1)) τ hτm hτI' (CC k S ν) (CC_countable S hν) (by
        intro s hs hsD
        have h2 : ν (K k s) = 0 := by
          by_contra h3; exact hsD ⟨hs, h3⟩
        rw [hb _ (K_meas k s), lintegral_eq_zero_iff (show Measurable fun t => τ t (K k s) from
          (Measure.measurable_coe (K_meas k s)).comp hτm)] at h2
        exact h2)
      filter_upwards [h1, hτI'] with t ht htI
      exact (ff_eq S htI hν fun s hs h2 => ht s hs fun h3 => h3.2 h2).symm)
  have h1 := hF mu0 (mu0_mem k)
  have h2 : ff k S mu0 = 0 := by
    have : GG k S mu0 = ∅ := by
      simp [GG, CC, mu0_K]
    ext x
    simp [ff, this]
  rw [h2] at h1
  have h3 : mu0 {x | F x ≠ 0} = 0 := h1
  obtain ⟨s, hs, h4⟩ := hS2 _ (maxi Θ k hk hδ _ h3)
  have h5 : ∀ y, sig k (s.1, y) {x | F x ≠ 0} = 0 := by simpa using h4
  have h6 : ∀ᵐ x ∂(sig k s), F x = 0 := h5 s.2
  have h7 := hF (sig k s) (sig_mem hk2 s)
  have h8 : ∀ᵐ x ∂(sig k s), x ∈ K k s := sig_K k s
  have h9 : sig k s (K k s) ≠ 0 := by
    intro h
    have := (prob_compl_eq_zero_iff (μ := sig k s) (K_meas k s)).1 (sig_K k s)
    rw [this] at h; exact one_ne_zero h
  have h10 : ∀ᵐ x ∂(sig k s), False := by
    filter_upwards [h6, h7, h8] with x a b c
    rw [a] at b
    have : x ∈ GG k S (sig k s) := mem_iUnion₂.2 ⟨s, ⟨hs, h9⟩, c⟩
    simp [ff, this] at b
  have h11 : (sig k s) univ = 0 := by simpa [ae_iff] using h10
  simp at h11
