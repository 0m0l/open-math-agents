import OMAStatements.S_mo_334845
/- References:
Joseph O’Rourke, Visibility in a growing orchard, 2019, https://mathoverflow.net/questions/334845
Anders Kaseorg, answer to Visibility in a growing orchard, 2021, https://mathoverflow.net/questions/334845
Günter Last and Mathew Penrose, Lectures on the Poisson Process, Mecke equation, 2017, https://doi.org/10.1017/9781316106599
-/

-- Problem: mo-334845 (statement written in this run, statements/mo-334845.lean)
-- Credit: @julianibarz



open MeasureTheory
open Set hiding center
open scoped ENNReal
open OMA.S_mo_334845

namespace OrchardChecks

theorem continuous_count (ij : ℕ × ℕ) :
    Continuous (fun ω : Orchard ↦ (ω ij).1) :=
  (continuous_apply ij).fst

theorem continuous_center (t : TreeIndex) : Continuous (fun ω : Orchard ↦ center ω t) := by
  have h := (continuous_apply (t.1, t.2.1) (A := fun _ ↦ Cell)).snd
  have h := (continuous_apply t.2.2).comp h
  unfold center
  refine (PiLp.continuous_toLp 2 _).comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.add (continuous_subtype_val.comp h.fst)
  · exact continuous_const.add (continuous_subtype_val.comp h.snd)

theorem isClosed_tree (t : TreeIndex) : IsClosed {ω : Orchard | IsTree ω t} := by
  exact (isClosed_discrete (s := {n : ℕ | t.2.2 < n})).preimage
    (continuous_count (t.1, t.2.1))

theorem isClosed_not_tree (t : TreeIndex) : IsClosed {ω : Orchard | ¬ IsTree ω t} := by
  exact (isClosed_discrete (s := {n : ℕ | ¬ t.2.2 < n})).preimage
    (continuous_count (t.1, t.2.1))

abbrev RadiusBall (r : ℝ) := Metric.closedBall (0 : Plane) r

def endpoint (t : TreeIndex) {r : ℝ} (z : Orchard × RadiusBall r) : Plane :=
  center z.1 t + (z.2 : Plane)

theorem continuous_endpoint (r : ℝ) (t : TreeIndex) :
    Continuous (endpoint t : Orchard × RadiusBall r → Plane) :=
  ((continuous_center t).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

def witness (r : ℝ) (t : TreeIndex) : Set (Orchard × RadiusBall r) :=
  {z | IsTree z.1 t ∧ dist (endpoint t z) (center z.1 t) = r ∧
    ∀ s, IsTree z.1 s → ∀ a : Icc (0 : ℝ) 1,
      r ≤ dist ((a : ℝ) • endpoint t z) (center z.1 s)}

theorem isClosed_clear (r : ℝ) (t s : TreeIndex) (a : Icc (0 : ℝ) 1) :
    IsClosed {z : Orchard × RadiusBall r | ¬ IsTree z.1 s ∨
      r ≤ dist ((a : ℝ) • endpoint t z) (center z.1 s)} := by
  have hs : Continuous fun z : Orchard × RadiusBall r ↦ center z.1 s :=
    (continuous_center s).comp continuous_fst
  have hsmul : Continuous fun z : Orchard × RadiusBall r ↦ (a : ℝ) • endpoint t z :=
    (continuous_endpoint r t).const_smul (a : ℝ)
  have hle : IsClosed {z : Orchard × RadiusBall r |
      r ≤ dist ((a : ℝ) • endpoint t z) (center z.1 s)} :=
    isClosed_le continuous_const (hsmul.dist hs)
  exact ((isClosed_not_tree s).preimage continuous_fst).union hle

theorem isClosed_witness (r : ℝ) (t : TreeIndex) : IsClosed (witness r t) := by
  let S : Set (Orchard × RadiusBall r) :=
    (Prod.fst ⁻¹' {ω | IsTree ω t}) ∩
      ({z | dist (endpoint t z) (center z.1 t) = r} ∩
        ⋂ s : TreeIndex, ⋂ a : Icc (0 : ℝ) 1,
          {z | ¬ IsTree z.1 s ∨ r ≤ dist ((a : ℝ) • endpoint t z) (center z.1 s)})
  have heq : witness r t = S := by
    ext z
    simp only [S, witness, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    constructor
    · rintro ⟨ht, hd, h⟩
      exact ⟨ht, hd, fun s a ↦ (em (IsTree z.1 s)).elim
        (fun hs ↦ Or.inr (h s hs a)) Or.inl⟩
    · rintro ⟨ht, hd, h⟩
      exact ⟨ht, hd, fun s hs a ↦ (h s a).resolve_left (not_not_intro hs)⟩
  rw [heq]
  exact ((isClosed_tree t).preimage continuous_fst).inter
    ((isClosed_eq ((continuous_endpoint r t).dist ((continuous_center t).comp continuous_fst))
      continuous_const).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ isClosed_clear r t s a))

theorem isClosed_visible (r : ℝ) (t : TreeIndex) : IsClosed {ω : Orchard | Visible ω r t} := by
  have : CompactSpace (RadiusBall r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := witness r t
  have hS : IsClosed S := isClosed_witness r t
  have hproj := isClosedMap_fst_of_compactSpace S hS
  suffices {ω : Orchard | Visible ω r t} = Prod.fst '' S by rwa [this]
  ext ω
  change Visible ω r t ↔ ω ∈ Prod.fst '' S
  constructor
  · rintro ⟨ht, p, hr, hblock⟩
    have hk : p - center ω t ∈ RadiusBall r := by
      change dist (p - center ω t) 0 ≤ r
      rw [dist_zero_right, ← dist_eq_norm, hr]
    refine ⟨(ω, ⟨p - center ω t, hk⟩), ?_, rfl⟩
    have he : endpoint t (ω, ⟨p - center ω t, hk⟩) = p := by simp [endpoint, sub_eq_add_neg, add_left_comm]
    refine ⟨ht, by simpa only [he] using hr, fun s hs a ↦ ?_⟩
    rw [he]
    apply hblock s hs
    rw [segment_eq_image]
    exact ⟨a, a.property, by simp⟩
  · rintro ⟨⟨ω', z⟩, ⟨ht, hr, hblock⟩, rfl⟩
    refine ⟨ht, endpoint t (ω', z), hr, fun s hs q hq ↦ ?_⟩
    rw [segment_eq_image] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    simpa only [smul_zero, zero_add] using hblock s hs ⟨a, ha⟩

theorem measurableSet_visible (r : ℝ) (t : TreeIndex) :
    MeasurableSet {ω : Orchard | Visible ω r t} :=
  (isClosed_visible r t).measurableSet

theorem visibleCount_toENNReal (ω : Orchard) (r : ℝ) :
    (visibleCount ω r : ℝ≥0∞) =
      ∑' t : TreeIndex, {u | Visible ω r u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
  unfold visibleCount
  rw [← tsum_subtype, ENNReal.tsum_const, mul_one]
  rfl

theorem lintegral_visibleCount (μ : Measure Orchard) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂μ) =
      ∑' t : TreeIndex, μ {ω | Visible ω r t} := by
  classical
  simp_rw [visibleCount_toENNReal]
  have he (t : TreeIndex) (ω : Orchard) :
      {u | Visible ω r u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
        {w | Visible w r t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    by_cases h : Visible ω r t <;> simp [indicator, h]
  simp_rw [he]
  rw [lintegral_tsum]
  · congr 1
    ext t
    exact lintegral_indicator_one (measurableSet_visible r t)
  · exact fun t ↦ (measurable_const.indicator (measurableSet_visible r t)).aemeasurable

def insertedVisible (ω : Orchard) (r : ℝ) (c : Plane) : Prop :=
  ∃ p : Plane, dist p c = r ∧
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c) ∧
    (∀ s, IsTree ω s → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω s))

private theorem closed_insertion_witness (r : ℝ) :
    IsClosed {q : (Orchard × Plane) × RadiusBall r |
      dist (q.1.2 + (q.2 : Plane)) q.1.2 = r ∧
        (∀ a : Icc (0 : ℝ) 1,
          r ≤ dist ((a : ℝ) • (q.1.2 + (q.2 : Plane))) q.1.2) ∧
        (∀ s, IsTree q.1.1 s → ∀ a : Icc (0 : ℝ) 1,
          r ≤ dist ((a : ℝ) • (q.1.2 + (q.2 : Plane))) (center q.1.1 s))} := by
  let Z := (Orchard × Plane) × RadiusBall r
  let c : Z → Plane := fun q ↦ q.1.2
  let ω : Z → Orchard := fun q ↦ q.1.1
  let endpoint : Z → Plane := fun q ↦ c q + (q.2 : Plane)
  have hc : Continuous c := continuous_snd.comp continuous_fst
  have hω : Continuous ω := continuous_fst.comp continuous_fst
  have hp : Continuous endpoint := hc.add (continuous_subtype_val.comp continuous_snd)
  have hdist (a : Icc (0 : ℝ) 1) (g : Z → Plane) (hg : Continuous g) :
      IsClosed {q | r ≤ dist ((a : ℝ) • endpoint q) (g q)} :=
    isClosed_le continuous_const ((hp.const_smul (a : ℝ)).dist hg)
  let S : Set Z :=
    {q | dist (endpoint q) (c q) = r} ∩ (⋂ a : Icc (0 : ℝ) 1, {q |
      r ≤ dist ((a : ℝ) • endpoint q) (c q)}) ∩
    ⋂ s : TreeIndex, ⋂ a : Icc (0 : ℝ) 1, {q | ¬ IsTree (ω q) s ∨
      r ≤ dist ((a : ℝ) • endpoint q) (center (ω q) s)}
  have hS : IsClosed S := by
    refine ((isClosed_eq (hp.dist hc) continuous_const).inter
      (isClosed_iInter fun a ↦ hdist a c hc)).inter (isClosed_iInter fun s ↦
        isClosed_iInter fun a ↦ ?_)
    exact ((isClosed_not_tree s).preimage hω).union (hdist a _ ((continuous_center s).comp hω))
  convert hS using 1
  ext q
  simp only [S, c, ω, endpoint, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂⟩, fun s a ↦ (em (IsTree q.1.1 s)).elim (fun hs ↦ Or.inr (h₃ s hs a)) Or.inl⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, h₂, fun s hs a ↦ (h₃ s a).resolve_left (not_not_intro hs)⟩

theorem isClosed_insertedVisible (r : ℝ) :
    IsClosed {z : Orchard × Plane | insertedVisible z.1 r z.2} := by
  have : CompactSpace (RadiusBall r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z := (Orchard × Plane) × RadiusBall r
  let w : Z → Plane := fun q ↦ q.1.2 + (q.2 : Plane)
  let S : Set Z := {q | dist (w q) q.1.2 = r ∧
    (∀ a : Icc (0 : ℝ) 1, r ≤ dist ((a : ℝ) • w q) q.1.2) ∧
    (∀ s, IsTree q.1.1 s → ∀ a : Icc (0 : ℝ) 1,
      r ≤ dist ((a : ℝ) • w q) (center q.1.1 s))}
  have hS : IsClosed S := closed_insertion_witness r
  have he : {z : Orchard × Plane | insertedVisible z.1 r z.2} = Prod.fst '' S := by
    ext z
    change insertedVisible z.1 r z.2 ↔ z ∈ Prod.fst '' S
    have hparam (p f : Plane) : (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q f) ↔
        ∀ a : Icc (0 : ℝ) 1, r ≤ dist ((a : ℝ) • p) f := by
      rw [segment_eq_image]
      simp only [forall_mem_image, smul_zero, zero_add, Subtype.forall]
    constructor
    · rintro ⟨p, hp, ht, hs⟩
      have hm : p - z.2 ∈ RadiusBall r := by
        change dist (p - z.2) 0 ≤ r
        rw [dist_zero_right, ← dist_eq_norm, hp]
      let q : Z := (z, ⟨p - z.2, hm⟩)
      have hw : w q = p := by simp [w, q, sub_eq_add_neg, add_left_comm]
      refine ⟨q, ?_, rfl⟩
      change dist (w q) z.2 = r ∧
        (∀ a : Icc (0 : ℝ) 1, r ≤ dist ((a : ℝ) • w q) z.2) ∧
        (∀ s, IsTree z.1 s → ∀ a : Icc (0 : ℝ) 1,
          r ≤ dist ((a : ℝ) • w q) (center z.1 s))
      rw [hw]
      exact ⟨hp, (hparam p z.2).mp ht, fun s h ↦ (hparam p _).mp (hs s h)⟩
    · rintro ⟨⟨z, b⟩, ⟨hr, ht, hs⟩, rfl⟩
      exact ⟨w (z,b), hr, (hparam _ _).mpr ht, fun s h ↦ (hparam _ _).mpr (hs s h)⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hS

end OrchardChecks


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace OrchardPalm

theorem product_restrict_eval {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (s : Finset ℕ) (n : ℕ) (hn : n ∉ s) :
    Measure.map (fun x : ℕ → A ↦ (s.restrict x, x n))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      (Measure.pi fun _ : s ↦ μ).prod μ := by
  let law : Measure (ℕ → A) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hind : iIndepFun (fun i (x : ℕ → A) ↦ x i) law :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hd : Disjoint s {n} := Finset.disjoint_singleton_right.mpr hn
  have hmeas : Measurable (fun x : ℕ → A ↦ s.restrict x) :=
    measurable_pi_lambda s.restrict fun i ↦ measurable_pi_apply (i : ℕ)
  have hpair : IndepFun (fun x : ℕ → A ↦ s.restrict x) (fun x : ℕ → A ↦ x n) law :=
    (hind.indepFun_finset s {n} hd (fun i ↦ measurable_pi_apply i)).comp
      measurable_id (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
  change law.map (fun x ↦ (s.restrict x, x n)) = _
  rw [hpair.map_prod_eq_prod_map_map hmeas.aemeasurable (measurable_pi_apply n).aemeasurable]
  exact congrArg₂ Measure.prod (Measure.infinitePi_map_restrict _) (Measure.infinitePi_map_eval _ _)

def fill {A : Type*} (a₀ : A) {s : Finset ℕ} (x : s → A) (j : ℕ) : A :=
  if hj : j ∈ s then x ⟨j, hj⟩ else a₀

theorem measurable_fill {A : Type*} [MeasurableSpace A] (a₀ : A) (s : Finset ℕ) :
    Measurable (fun x : s → A ↦ fill a₀ x) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ∈ s
  · simpa only [fill, dif_pos hj] using measurable_pi_apply (⟨j, hj⟩ : s)
  · simpa [fill, hj] using (measurable_const (c := a₀) : Measurable (fun _ : s → A ↦ a₀))

theorem lintegral_mark_prefix {A : Type*} [MeasurableSpace A]
    (a₀ : A) (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ)
    (F : A × (ℕ → A) → ℝ≥0∞) (hF : Measurable F)
    (hprefix : ∀ z x y, (∀ k < n, x k = y k) → F (z, x) = F (z, y)) :
    (∫⁻ x, F (x n, x) ∂Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      ∫⁻ z, ∫⁻ x, F (z, x) ∂Measure.infinitePi (fun _ : ℕ ↦ μ) ∂μ := by
  let s := Finset.range n
  let ν : Measure (s → A) := Measure.pi (fun _ ↦ μ)
  let L : Measure (ℕ → A) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let G : (s → A) × A → ℝ≥0∞ := fun p ↦ F (p.2, fill a₀ p.1)
  let cut : (ℕ → A) → (s → A) × A := fun x ↦ (s.restrict x, x n)
  have hres : Measurable (fun x : ℕ → A ↦ s.restrict x) :=
    measurable_pi_lambda s.restrict fun i ↦ measurable_pi_apply (i : ℕ)
  have hG : Measurable G :=
    hF.comp (measurable_snd.prodMk ((measurable_fill a₀ s).comp measurable_fst))
  have hfill (x : ℕ → A) (k : ℕ) (hk : k < n) : fill a₀ (s.restrict x) k = x k := by
    simp [fill, s, hk, Finset.restrict]
  have hc (z : A) :
      (∫⁻ x, F (z, fill a₀ x) ∂ν) = ∫⁻ x, F (z, x) ∂L := by
    have hz : Measurable (fun x : s → A ↦ F (z, fill a₀ x)) :=
      hF.comp (measurable_const.prodMk (measurable_fill a₀ s))
    rw [show ν = L.map (fun x ↦ s.restrict x) from (Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ) (I := s)).symm,
      lintegral_map hz hres]
    exact lintegral_congr fun x ↦ hprefix z _ _ (hfill x)
  calc
    _ = ∫⁻ x, G (cut x) ∂L := lintegral_congr fun x ↦ (hprefix (x n) _ _ (hfill x)).symm
    _ = ∫⁻ p, G p ∂L.map cut := (lintegral_map hG (hres.prodMk (measurable_pi_apply n))).symm
    _ = ∫⁻ p, G p ∂ν.prod μ := by
      have hp : L.map cut = ν.prod μ := product_restrict_eval μ s n (by simp [s])
      rw [hp]
    _ = _ := by
      rw [lintegral_prod_symm G hG.aemeasurable]
      exact lintegral_congr hc

theorem lintegral_mark_swap {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (k n : ℕ)
    (F : A × (ℕ → A) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : ℕ → A, F (x k, fun j ↦ x (Equiv.swap k n j))
       ∂Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      ∫⁻ x : ℕ → A, F (x n, x) ∂Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  let L : Measure (ℕ → A) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let e : (ℕ → A) → (ℕ → A) := fun x j ↦ x (Equiv.swap k n j)
  have he : Measurable e := measurable_pi_lambda _ (fun j ↦ measurable_pi_apply (Equiv.swap k n j))
  have hmap : L.map e = L := by
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ A) (Equiv.swap k n)) = e := by
      funext x j
      obtain ⟨l, rfl⟩ := (Equiv.swap k n).surjective j
      change Equiv.piCongrLeft (fun _ : ℕ ↦ A) (Equiv.swap k n) x (Equiv.swap k n l)
        = x (Equiv.swap k n (Equiv.swap k n l))
      rw [Equiv.piCongrLeft_apply_apply, Equiv.swap_apply_self]
    rw [← heq]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) (Equiv.swap k n)
  have hG : Measurable (fun x : ℕ → A ↦ F (x n, x)) :=
    hF.comp ((measurable_pi_apply n).prodMk measurable_id)
  have hx (x : ℕ → A) : x (Equiv.swap k n n) = x k := congrArg x (Equiv.swap_apply_right k n)
  simp only [← hx]
  change (∫⁻ x, F ((e x) n, e x) ∂L) = ∫⁻ x, F (x n, x) ∂L
  rw [← lintegral_map hG he, hmap]

private theorem poisson_singleton (d : ℝ≥0) (n : ℕ) :
    poissonMeasure d {n} = ENNReal.ofReal (Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial) := by
  rw [← poissonMeasure_real_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poisson_succ (d : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * poissonMeasure d {n + 1} =
      (d : ℝ≥0∞) * poissonMeasure d {n} := by
  have h :
      ((n : ℝ) + 1) * (Real.exp (-(d : ℝ)) * (d : ℝ) ^ (n + 1) / (n + 1).factorial) =
      (d : ℝ) * (Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    field_simp
  rw [poisson_singleton, poisson_singleton]
  have he := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul d.coe_nonneg] at he
  have hn : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  simpa [hn] using he


theorem poisson_lintegral (d : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, f n ∂poissonMeasure d) = ∑' n, poissonMeasure d {n} * f n := by
  conv_lhs => rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_of_countable f),
    ← poisson_singleton]

def deleteMark {A : Type*} (c : ℕ × (ℕ → A)) (k : ℕ) : A × (ℕ × (ℕ → A)) :=
  (c.2 k, c.1 - 1, fun j ↦ c.2 (Equiv.swap k (c.1 - 1) j))

theorem measurable_deleteMark {A : Type*} [MeasurableSpace A] (k : ℕ) :
    Measurable (fun c : ℕ × (ℕ → A) ↦ deleteMark c k) := by
  have hmk (j : ℕ) : Measurable (fun c : ℕ × (ℕ → A) ↦ c.2 (Equiv.swap k (c.1 - 1) j)) := by
    intro U hU
    have hpre : (fun c : ℕ × (ℕ → A) ↦ c.2 (Equiv.swap k (c.1 - 1) j)) ⁻¹' U =
        ⋃ n : ℕ, {c : ℕ × (ℕ → A) | c.1 = n ∧ c.2 (Equiv.swap k (n - 1) j) ∈ U} := by
      ext c
      simp only [mem_iUnion, mem_preimage, mem_ofPred_eq]
      constructor
      · exact fun h ↦ ⟨c.1, rfl, h⟩
      · rintro ⟨n, rfl, h⟩
        exact h
    rw [hpre]
    exact MeasurableSet.iUnion (fun n ↦ by
      exact (measurable_fst (measurableSet_singleton n)).inter
        (((measurable_pi_apply (Equiv.swap k (n - 1) j)).comp measurable_snd) hU))
  exact ((measurable_pi_apply k).comp measurable_snd).prodMk
    (((measurable_of_countable (fun n : ℕ ↦ n - 1)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ hmk))

theorem cell_palm {A : Type*} [MeasurableSpace A] (a₀ : A)
    (μ : Measure A) [IsProbabilityMeasure μ] (d : ℝ≥0)
    (F : A × (ℕ × (ℕ → A)) → ℝ≥0∞) (hF : Measurable F)
    (hprefix : ∀ z n x y, (∀ k < n, x k = y k) → F (z, n, x) = F (z, n, y)) :
    (∫⁻ c, ∑ k ∈ Finset.range c.1, F (deleteMark c k)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ ↦ μ))) =
      (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ c, F (z, c)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) ∂μ := by
  let L : Measure (ℕ → A) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let P : Measure (ℕ × (ℕ → A)) := (poissonMeasure d).prod L
  let fs : (ℕ × (ℕ → A)) → ℝ≥0∞ :=
    fun c ↦ ∑ k ∈ Finset.range c.1, F (deleteMark c k)
  have he (c : ℕ × (ℕ → A)) : fs c =
      ∑' k, if k < c.1 then F (deleteMark c k) else 0 := by
    rw [tsum_eq_sum (s := Finset.range c.1)]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (Finset.mem_range.mp hk)]
    · intro k hk
      rw [if_neg (fun h ↦ hk (Finset.mem_range.mpr h))]
  have hfs : Measurable fs := by
    rw [funext he]
    exact Measurable.tsum fun k ↦
      (hF.comp (measurable_deleteMark k)).ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hm (n : ℕ) : Measurable (fun z : A × (ℕ → A) ↦ F (z.1, n, z.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hcase (n : ℕ) :
      (∫⁻ x, fs (n + 1, x) ∂L) =
        (n + 1 : ℝ≥0∞) * ∫⁻ z, ∫⁻ x, F (z, n, x) ∂L ∂μ := by
    change (∫⁻ x, ∑ k ∈ Finset.range (n + 1), F (deleteMark (n + 1, x) k) ∂L) = _
    have hs (k : ℕ) : Measurable (fun x : ℕ → A ↦ F (deleteMark (n + 1, x) k)) :=
      (hF.comp (measurable_deleteMark k)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_finsetSum (Finset.range (n + 1)) (fun k _ ↦ hs k)]
    have hterm (k : ℕ) : (∫⁻ x, F (deleteMark (n + 1, x) k) ∂L) =
        ∫⁻ z, ∫⁻ x, F (z, n, x) ∂L ∂μ := by
      simp only [deleteMark, Nat.add_sub_cancel]
      rw [lintegral_mark_swap μ k n (fun z : A × (ℕ → A) ↦ F (z.1, n, z.2)) (hm n)]
      exact lintegral_mark_prefix a₀ μ n (fun z ↦ F (z.1, n, z.2)) (hm n)
        (fun z x y ↦ hprefix z n x y)
    simp_rw [hterm]
    simp [nsmul_eq_mul]
  change (∫⁻ c, fs c ∂P) = _
  rw [show P = (poissonMeasure d).prod L from rfl, lintegral_prod fs hfs.aemeasurable,
    poisson_lintegral d, tsum_eq_zero_add' ENNReal.summable]
  have hz : (∫⁻ x, fs (0, x) ∂L) = 0 :=
    (lintegral_congr fun x ↦ show fs (0, x) = 0 by simp [fs]).trans lintegral_zero
  simp only [hz, mul_zero, zero_add, hcase]
  simp_rw [← mul_assoc, mul_comm (poissonMeasure d {_}) (_ + 1), poisson_succ, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
  have hM : Measurable (fun c : ℕ × (ℕ → A) ↦ ∫⁻ z, F (z, c) ∂μ) :=
    Measurable.lintegral_prod_left (f := fun z c ↦ F (z, c)) hF
  rw [lintegral_prod _ hM.aemeasurable, poisson_lintegral d]
  apply tsum_congr
  intro n
  congr 1
  exact (lintegral_prod (fun p : A × (ℕ → A) ↦ F (p.1, n, p.2)) (hm n).aemeasurable).symm.trans
    (lintegral_prod_symm _ (hm n).aemeasurable)

end OrchardPalm


open MeasureTheory Set
open scoped ENNReal

namespace OrchardSplit

theorem infinitePi_sum_split {ι κ : Type*} {X : ι ⊕ κ → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi X).symm
      ((Measure.infinitePi fun i => μ (.inl i)).prod
        (Measure.infinitePi fun i => μ (.inr i))) (Measure.infinitePi μ) where
  measurable := (MeasurableEquiv.sumPiEquivProdPi X).symm.measurable
  map_eq := by
    classical
    apply Measure.eq_infinitePi
    intro s t ht
    have hpre :
        (MeasurableEquiv.sumPiEquivProdPi X).symm ⁻¹' Set.pi (↑s) t =
          (Set.pi (↑s.toLeft) (fun i => t (.inl i))) ×ˢ
            (Set.pi (↑s.toRight) (fun i => t (.inr i))) := by
      ext x
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      constructor
      · intro h
        constructor
        · intro i hi
          exact h (.inl i) (Finset.mem_toLeft.1 hi)
        · intro i hi
          exact h (.inr i) (Finset.mem_toRight.1 hi)
      · rintro ⟨hl, hr⟩ (i | i) hi
        · exact hl i (Finset.mem_toLeft.2 hi)
        · exact hr i (Finset.mem_toRight.2 hi)
    rw [Measure.map_apply (MeasurableEquiv.sumPiEquivProdPi X).symm.measurable
      (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), hpre,
      Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht (.inl i)),
      Measure.infinitePi_pi _ (fun i _ => ht (.inr i)),
      Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
def join {ι A : Type*} [DecidableEq ι] (i : ι)
    (x : A × ({j : ι // j ≠ i} → A)) : ι → A :=
  fun j ↦ if h : j = i then x.1 else x.2 ⟨j, h⟩

theorem measurePreserving_join {ι A : Type*} [DecidableEq ι] [MeasurableSpace A]
    (i : ι) (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (join i)
      (μ.prod (Measure.infinitePi (fun _ : {j : ι // j ≠ i} ↦ μ)))
      (Measure.infinitePi (fun _ : ι ↦ μ)) := by
  let P : ι → Prop := fun j ↦ j = i
  let I := Subtype P
  let J := {j : ι // j ≠ i}
  let e : I ⊕ J ≃ ι := Equiv.sumCompl P
  let L : Measure (I → A) := Measure.infinitePi (fun _ : I ↦ μ)
  let R : Measure (J → A) := Measure.infinitePi (fun _ : J ↦ μ)
  let a : I := ⟨i, rfl⟩
  have hconst : MeasurePreserving (fun x : A ↦ (fun _ : I ↦ x)) μ L := by
    have hm : Measurable (fun x : A ↦ (fun _ : I ↦ x)) :=
      measurable_pi_lambda _ (fun _ ↦ measurable_id)
    refine ⟨hm, ?_⟩
    classical
    apply Measure.eq_infinitePi
    intro s t ht
    have hmem (b : I) : b = a := Subtype.ext b.property
    have hsub : s ⊆ {a} := fun b _ ↦ Finset.mem_singleton.mpr (hmem b)
    by_cases h : a ∈ s
    · have hs : s = {a} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h)
      simp only [hs]
      rw [Measure.map_apply hm
        (MeasurableSet.pi ({a} : Finset I).countable_toSet (fun b _ ↦ ht b))]
      have he : (fun x : A ↦ fun _ : I ↦ x) ⁻¹' (↑({a} : Finset I) : Set I).pi t = t a := by
        ext x
        simp
      rw [he, Finset.prod_singleton]
    · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ h (hmem b ▸ hb)
      simp [hs, Measure.map_apply hm MeasurableSet.univ]
  have h1 : MeasurePreserving (fun x : A × (J → A) ↦ ((fun _ : I ↦ x.1), x.2))
      (μ.prod R) (L.prod R) :=
    hconst.prod (MeasurePreserving.id (μ := R))
  have h2 := infinitePi_sum_split (X := fun _ : I ⊕ J ↦ A) (fun _ ↦ μ)
  have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ A) e)
      (Measure.infinitePi (fun _ : I ⊕ J ↦ μ)) (Measure.infinitePi (fun _ : ι ↦ μ)) :=
    ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ A) e).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : ι ↦ μ) e⟩
  have he : join i =
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ A) e ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ A)).symm ∘
        (fun x : A × (J → A) ↦ ((fun _ : I ↦ x.1), x.2)) := by
    funext x j
    by_cases hj : j = i <;> simp [join, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm, e, Equiv.sumCompl, P, hj]
  rw [he]
  exact (h3.comp h2).comp h1

end OrchardSplit

namespace OrchardInsertion

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_334845
open OrchardChecks OrchardPalm OrchardSplit

abbrev Square := ℕ × ℕ
abbrev Mark := unitInterval × unitInterval
abbrev Rest (i : Square) := {j : Square // j ≠ i} → Cell

def position (i : Square) (a : Mark) : Plane :=
  !₂[(i.1 : ℝ) + (a.1 : ℝ), (i.2 : ℝ) + (a.2 : ℝ)]

theorem continuous_position (i : Square) : Continuous (position i) := by
  unfold position
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_const.add (continuous_subtype_val.comp continuous_fst)
  · exact continuous_const.add (continuous_subtype_val.comp continuous_snd)

def sites (ω : Orchard) : Set Plane :=
  {c | ∃ (i : Square) (k : ℕ), k < (ω i).1 ∧ position i ((ω i).2 k) = c}

theorem visible_iff_sites (ω : Orchard) (r : ℝ) (i : Square) (k : ℕ) :
    Visible ω r (i.1, i.2, k) ↔
      k < (ω i).1 ∧ ∃ p : Plane, dist p (position i ((ω i).2 k)) = r ∧
        ∀ c ∈ sites ω, ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c := by
  have he (p : Plane) :
      (∀ s, IsTree ω s → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω s)) ↔
      ∀ c ∈ sites ω, ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c := by
    constructor
    · rintro h _ ⟨j, l, hl, rfl⟩
      exact h (j.1, j.2, l) hl
    · intro h s hs
      exact h _ ⟨(s.1, s.2.1), s.2.2, hs, rfl⟩
  change (_ ∧ ∃ p, _ ∧ _) ↔ _
  simp only [he]
  rfl

theorem inserted_iff_sites (ω : Orchard) (r : ℝ) (x : Plane) :
    insertedVisible ω r x ↔ ∃ p : Plane, dist p x = r ∧
      ∀ c ∈ insert x (sites ω), ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c := by
  have he (p : Plane) :
      (∀ s, IsTree ω s → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω s)) ↔
      ∀ c ∈ sites ω, ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c := by
    constructor
    · rintro h _ ⟨j, l, hl, rfl⟩
      exact h (j.1, j.2, l) hl
    · intro h s hs
      exact h _ ⟨(s.1, s.2.1), s.2.2, hs, rfl⟩
  simp only [insertedVisible, he, forall_mem_insert]

theorem sites_delete (i : Square) (w : Rest i) (c : Cell) (k : ℕ) (hk : k < c.1) :
    sites (join i (c, w)) =
      insert (position i ((deleteMark c k).1)) (sites (join i ((deleteMark c k).2, w))) := by
  let n := c.1 - 1
  have hn : n + 1 = c.1 := by dsimp [n]; omega
  have hkn : k ≤ n := by omega
  have hswap {l : ℕ} (hl : l < n) : Equiv.swap k n l < c.1 := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hswap' {l : ℕ} (hl : l < c.1) (hlk : l ≠ k) : Equiv.swap k n l < n := by
    rw [Equiv.swap_apply_def, if_neg hlk]
    split_ifs with hln <;> omega
  ext x
  constructor
  · rintro ⟨j, l, hl, rfl⟩
    by_cases hji : j = i
    · subst j
      have hl' : l < c.1 := by simpa [join] using hl
      by_cases hlk : l = k
      · subst l
        exact mem_insert_iff.mpr (Or.inl (by simp [join, deleteMark]))
      · apply mem_insert_iff.mpr
        refine Or.inr ⟨i, Equiv.swap k n l, ?_, ?_⟩
        · simpa [join, deleteMark, n] using hswap' hl' hlk
        · simp [join, deleteMark, n, Equiv.swap_apply_self]
    · apply mem_insert_iff.mpr
      refine Or.inr ⟨j, l, ?_, ?_⟩
      · simpa [join, hji] using hl
      · simp [join, hji]
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | ⟨j, l, hl, rfl⟩
    · exact ⟨i, k, by simpa [join] using hk, by simp [join, deleteMark]⟩
    · by_cases hji : j = i
      · subst j
        have hl' : l < n := by simpa [join, deleteMark, n] using hl
        exact ⟨i, Equiv.swap k n l, by simpa [join] using hswap hl',
          by simp [join, deleteMark, n]⟩
      · exact ⟨j, l, by simpa [join, hji] using hl, by simp [join, hji]⟩

theorem visible_delete (i : Square) (w : Rest i) (c : Cell) (k : ℕ)
    (hk : k < c.1) (r : ℝ) :
    Visible (join i (c, w)) r (i.1, i.2, k) ↔ insertedVisible
      (join i ((deleteMark c k).2, w)) r (position i ((deleteMark c k).1)) := by
  rw [visible_iff_sites, inserted_iff_sites, sites_delete i w c k hk]
  simp [join, deleteMark, hk]

theorem inserted_prefix (i : Square) (w : Rest i) (r : ℝ) (a : Mark) (n : ℕ)
    (x y : ℕ → Mark) (hxy : ∀ k < n, x k = y k) :
    insertedVisible (join i ((n, x), w)) r (position i a) ↔
      insertedVisible (join i ((n, y), w)) r (position i a) := by
  have he : sites (join i ((n, x), w)) = sites (join i ((n, y), w)) := by
    ext z
    change (∃ j k, _ ∧ _) ↔ (∃ j k, _ ∧ _)
    refine exists_congr fun j ↦ exists_congr fun k ↦ ?_
    by_cases hj : j = i
    · subst j
      have heq : (k < n ∧ position i (x k) = z) ↔ (k < n ∧ position i (y k) = z) :=
        and_congr_right fun hk ↦ by rw [hxy k hk]
      simpa [join] using heq
    · simp [join, hj]
  rw [inserted_iff_sites, inserted_iff_sites, he]


private theorem cell_isProbability (d : ℝ≥0) : IsProbabilityMeasure (cellLaw d) := by
  unfold cellLaw
  infer_instance

noncomputable def insertedIndicator (r : ℝ) (z : Orchard × Plane) : ℝ≥0∞ :=
  {q : Orchard × Plane | insertedVisible q.1 r q.2}.indicator (fun _ ↦ 1) z

theorem measurable_insertedIndicator (r : ℝ) : Measurable (insertedIndicator r) :=
  measurable_const.indicator (isClosed_insertedVisible r).measurableSet

noncomputable def insertedProbability (d : ℝ≥0) (r : ℝ) (p : Plane) : ℝ≥0∞ :=
  ∫⁻ ω, insertedIndicator r (ω, p) ∂orchardLaw d

theorem insertedProbability_measurable (d : ℝ≥0) (r : ℝ) :
    Measurable (insertedProbability d r) := by
  have : IsProbabilityMeasure (orchardLaw d) := by
    have : ∀ i : Square, IsProbabilityMeasure (cellLaw d) := fun _ ↦ cell_isProbability d
    unfold orchardLaw
    infer_instance
  exact Measurable.lintegral_prod_left (f := fun ω p ↦ insertedIndicator r (ω, p))
    (measurable_insertedIndicator r)

noncomputable def indexIndicator (r : ℝ) (t : TreeIndex) (ω : Orchard) : ℝ≥0∞ :=
  {w : Orchard | Visible w r t}.indicator (fun _ ↦ 1) ω

theorem measurable_indexIndicator (r : ℝ) (t : TreeIndex) :
    Measurable (indexIndicator r t) :=
  measurable_const.indicator (measurableSet_visible r t)

private theorem lintegral_rotate {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μa : Measure A) (μb : Measure B) (μc : Measure C)
    [SFinite μa] [SFinite μb] [SFinite μc]
    (F : A × B × C → ℝ≥0∞) (hF : Measurable F) (d : ℝ≥0∞) :
    (∫⁻ c, d * ∫⁻ a, ∫⁻ b, F (a,b,c) ∂μb ∂μa ∂μc) =
      d * ∫⁻ a, ∫⁻ p, F (a,p) ∂μb.prod μc ∂μa := by
  let H : A × C → ℝ≥0∞ := fun p ↦ ∫⁻ b, F (p.1,b,p.2) ∂μb
  have hH : Measurable H :=
    Measurable.lintegral_prod_right (f := fun (p : A × C) b ↦ F (p.1,b,p.2))
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hW : Measurable (fun c : C ↦ ∫⁻ a, H (a,c) ∂μa) :=
    Measurable.lintegral_prod_left (f := fun a c ↦ H (a,c)) hH
  change (∫⁻ c, d * ∫⁻ a, H (a,c) ∂μa ∂μc) = _
  rw [lintegral_const_mul _ hW, ← lintegral_prod_symm H hH.aemeasurable,
    lintegral_prod H hH.aemeasurable]
  congr 1
  apply lintegral_congr
  intro a
  have hA : Measurable (fun p : B × C ↦ F (a, p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod_symm (fun p : B × C ↦ F (a,p)) hA.aemeasurable).symm

theorem integrate_over_other_cells (d : ℝ≥0) (r : ℝ) (i : Square)
    (μ : Measure Cell) (ν : Measure (Rest i)) [SFinite μ] [SFinite ν]
    (hj : MeasurePreserving (join i) (μ.prod ν) (orchardLaw d)) :
    (∫⁻ w, (d : ℝ≥0∞) * ∫⁻ a : Mark, ∫⁻ c, insertedIndicator r
      (join i (c,w), position i a) ∂μ ∂volume ∂ν) =
      (d : ℝ≥0∞) * ∫⁻ a : Mark, insertedProbability d r (position i a) := by
  let F : Mark × Cell × Rest i → ℝ≥0∞ :=
    fun p ↦ insertedIndicator r (join i p.2, position i p.1)
  have hF : Measurable F :=
    (measurable_insertedIndicator r).comp ((hj.measurable.comp measurable_snd).prodMk
      ((continuous_position i).measurable.comp measurable_fst))
  have hlast (a : Mark) :
      (∫⁻ p : Cell × Rest i, F (a,p) ∂μ.prod ν) = insertedProbability d r (position i a) := by
    have hm : Measurable (fun ω : Orchard ↦ insertedIndicator r (ω, position i a)) :=
      (measurable_insertedIndicator r).comp (measurable_id.prodMk measurable_const)
    exact hj.lintegral_comp hm
  calc
    _ = (d : ℝ≥0∞) * ∫⁻ a : Mark, ∫⁻ p, F (a,p) ∂μ.prod ν :=
      lintegral_rotate volume μ ν F hF _
    _ = _ := congrArg ((d : ℝ≥0∞) * ·) (lintegral_congr hlast)

theorem cell_expectation (d : ℝ≥0) (r : ℝ) (i : Square) :
    (∫⁻ ω, ∑' k, indexIndicator r (i.1, i.2, k) ω ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ a : Mark, insertedProbability d r (position i a) := by
  classical
  let μ : Measure Cell := cellLaw d
  let ν : Measure (Rest i) := Measure.infinitePi (fun _ ↦ μ)
  let markLaw : Measure Mark := volume
  have : IsProbabilityMeasure μ := cell_isProbability d
  have hj : MeasurePreserving (join i) (μ.prod ν) (orchardLaw d) :=
    measurePreserving_join i μ
  let G : Orchard → ℝ≥0∞ := fun ω ↦ ∑' k, indexIndicator r (i.1, i.2, k) ω
  have hG : Measurable G := Measurable.tsum fun k ↦ measurable_indexIndicator r (i.1, i.2, k)
  let F : Mark × Cell × Rest i → ℝ≥0∞ :=
    fun p ↦ insertedIndicator r (join i p.2, position i p.1)
  have hF : Measurable F :=
    (measurable_insertedIndicator r).comp ((hj.measurable.comp measurable_snd).prodMk
      ((continuous_position i).measurable.comp measurable_fst))
  have hF₁ (w : Rest i) : Measurable (fun z : Mark × Cell ↦ F (z.1, z.2, w)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have he (c : Cell) (w : Rest i) :
      G (join i (c, w)) =
        ∑ k ∈ Finset.range c.1, F ((deleteMark c k).1, (deleteMark c k).2, w) := by
    unfold G
    rw [tsum_eq_sum (s := Finset.range c.1)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hh := visible_delete i w c k (Finset.mem_range.mp hk) r
      unfold indexIndicator F insertedIndicator
      simp only [indicator, mem_ofPred_eq]
      exact if_congr hh rfl rfl
    · intro k hk
      have hn : ¬ Visible (join i (c,w)) r (i.1, i.2, k) := by
        intro h
        exact hk (Finset.mem_range.mpr (by simpa [join, IsTree] using h.1))
      simp [indexIndicator, hn]
  have hcp (w : Rest i) :
      (∫⁻ c, G (join i (c, w)) ∂μ) =
        (d : ℝ≥0∞) * ∫⁻ a, ∫⁻ c, F (a,c,w) ∂μ ∂markLaw := by
    simp_rw [he]
    exact cell_palm (Classical.choice inferInstance : Mark) markLaw d
      (fun z ↦ F (z.1, z.2, w)) (hF₁ w) (fun a n x y hxy ↦ by
        have hh := inserted_prefix i w r a n x y hxy
        simp only [F, insertedIndicator, indicator, mem_ofPred_eq]
        exact if_congr hh rfl rfl)
  change (∫⁻ ω, G ω ∂orchardLaw d) = _
  rw [← hj.lintegral_comp hG,
    lintegral_prod_symm (fun p : Cell × Rest i ↦ G (join i p))
      (hG.comp hj.measurable).aemeasurable]
  simp_rw [hcp]
  exact integrate_over_other_cells d r i μ ν hj

theorem count_expectation (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
    (d : ℝ≥0∞) * ∑' i : Square, ∫⁻ a : Mark, insertedProbability d r (position i a) := by
  rw [lintegral_visibleCount]
  let e : Square × ℕ ≃ TreeIndex := Equiv.prodAssoc ℕ ℕ ℕ
  rw [← e.tsum_eq (fun t : TreeIndex ↦ orchardLaw d {ω | Visible ω r t})]
  change (∑' c : Square × ℕ, orchardLaw d {ω | Visible ω r (c.1.1, c.1.2, c.2)}) = _
  let J : Square → ℕ → ℝ≥0∞ := fun i k ↦ orchardLaw d {ω | Visible ω r (i.1, i.2, k)}
  change (∑' c : Square × ℕ, J c.1 c.2) = _
  rw [ENNReal.tsum_prod (f := J)]
  change (∑' (i : Square) (k : ℕ), orchardLaw d {ω | Visible ω r (i.1, i.2, k)}) = _
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← cell_expectation]
  rw [lintegral_tsum (fun k ↦ (measurable_indexIndicator r (i.1, i.2, k)).aemeasurable)]
  apply tsum_congr
  intro k
  exact (lintegral_indicator_one (measurableSet_visible r (i.1, i.2, k))).symm

end OrchardInsertion


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_334845

namespace OrchardChecks

theorem poisson_singleton (d : ℝ≥0) (n : ℕ) :
    poissonMeasure d {n} = ENNReal.ofReal (Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial) := by
  rw [← poissonMeasure_real_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem poisson_generating (d x : ℝ≥0) :
    (∑' n : ℕ, poissonMeasure d {n} * (x : ℝ≥0∞) ^ n) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * ((x : ℝ) - 1))) := by
  let f := fun n : ℕ ↦ Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial * (x : ℝ) ^ n
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have he (n : ℕ) : f n = Real.exp ((d : ℝ) * ((x : ℝ) - 1)) *
      (Real.exp (-((d * x : ℝ≥0) : ℝ)) * ((d * x : ℝ≥0) : ℝ) ^ n / n.factorial) := by
    dsimp [f]
    rw [mul_pow]
    have hx : Real.exp ((d : ℝ) * ((x : ℝ) - 1)) * Real.exp (-((d : ℝ) * (x : ℝ))) =
        Real.exp (-(d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = (Real.exp ((d : ℝ) * ((x : ℝ) - 1)) * Real.exp (-((d : ℝ) * (x : ℝ)))) *
          (d : ℝ) ^ n * (x : ℝ) ^ n / n.factorial := by rw [hx]; ring
      _ = _ := by ring
  have hsum : HasSum f (Real.exp ((d : ℝ) * ((x : ℝ) - 1))) := by
    simpa only [mul_one, ← he] using ((hasSum_one_poissonMeasure (d * x)).mul_left
      (Real.exp ((d : ℝ) * ((x : ℝ) - 1))))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hf hsum.summable]
  apply tsum_congr
  intro n
  rw [poisson_singleton]
  change _ = ENNReal.ofReal (_ * (x : ℝ) ^ n)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow x.coe_nonneg]
  simp

theorem cell_avoid (d : ℝ≥0) {U : Set (unitInterval × unitInterval)}
    (hU : MeasurableSet U) :
    cellLaw d {c | ∀ k < c.1, c.2 k ∉ U} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (volume U).toReal)) := by
  let V : ℕ → Set (ℕ → unitInterval × unitInterval) :=
    fun n ↦ (↑(Finset.range n) : Set ℕ).pi (fun _ ↦ Uᶜ)
  let C : ℕ → Set Cell := fun n ↦ {n} ×ˢ V n
  have hV (n : ℕ) : MeasurableSet (V n) :=
    MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ ↦ hU.compl
  have hC (n : ℕ) : MeasurableSet (C n) := (measurableSet_singleton n).prod (hV n)
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun c hm hn ↦ hmn ?_
    exact ((Set.mem_singleton_iff.mp hm.1).symm.trans (Set.mem_singleton_iff.mp hn.1))
  have he : {c : Cell | ∀ k < c.1, c.2 k ∉ U} = ⋃ n, C n := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, C, mem_prod, mem_singleton_iff, V, mem_pi,
      Finset.mem_coe, Finset.mem_range, mem_compl_iff]
    constructor
    · exact fun h ↦ ⟨c.1, rfl, h⟩
    · rintro ⟨n, rfl, hn⟩
      exact hn
  rw [he, measure_iUnion hd hC]
  let x := (volume Uᶜ).toNNReal
  have hx : (x : ℝ≥0∞) = volume Uᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hm (n : ℕ) : cellLaw d (C n) = poissonMeasure d {n} * (x : ℝ≥0∞) ^ n := by
    change cellLaw d ({n} ×ˢ (↑(Finset.range n) : Set ℕ).pi (fun _ ↦ Uᶜ)) = _
    rw [cellLaw, Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ ↦ hU.compl), hx]
    simp
  simp_rw [hm]
  rw [poisson_generating d x]
  have hx' : (x : ℝ) = 1 - (volume U).toReal := by
    change (volume Uᶜ).toReal = _
    rw [measure_compl hU (measure_ne_top _ _), measure_univ]
    exact ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top
  rw [hx']
  congr 2
  ring

theorem orchard_avoid (d : ℝ≥0) (I : Finset (ℕ × ℕ))
    (U : ℕ × ℕ → Set (unitInterval × unitInterval))
    (hU : ∀ i ∈ I, MeasurableSet (U i)) :
    orchardLaw d {ω | ∀ i ∈ I, ∀ k < (ω i).1, (ω i).2 k ∉ U i} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ i ∈ I, (volume (U i)).toReal)) := by
  let C : ℕ × ℕ → Set Cell := fun i ↦ {c | ∀ k < c.1, c.2 k ∉ U i}
  have hC (i) (hi : i ∈ I) : MeasurableSet (C i) := by
    have he : C i = ⋂ k : ℕ, {c : Cell | k < c.1 → c.2 k ∉ U i} := by
      ext c
      simp only [C, mem_ofPred_eq, mem_iInter]
    rw [he]
    apply MeasurableSet.iInter
    intro k
    have he : {c : Cell | k < c.1 → c.2 k ∉ U i} =
        Prod.fst ⁻¹' Iic k ∪ (fun c : Cell ↦ c.2 k) ⁻¹' (U i)ᶜ := by
      ext c
      simp [not_lt, imp_iff_not_or]
    rw [he]
    exact (measurable_fst measurableSet_Iic).union
      (((measurable_pi_apply k).comp measurable_snd) (hU i hi).compl)
  have hprob : ∀ _ : ℕ × ℕ, IsProbabilityMeasure (cellLaw d) := by
    intro i
    unfold cellLaw
    infer_instance
  have he : {ω : Orchard | ∀ i ∈ I, ∀ k < (ω i).1, (ω i).2 k ∉ U i} =
      (↑I : Set (ℕ × ℕ)).pi C := by
    ext ω
    rfl
  rw [he, orchardLaw, Measure.infinitePi_pi (fun _ : ℕ × ℕ ↦ cellLaw d) (hμ := hprob) hC]
  have hprod := fun i (hi : i ∈ I) ↦ cell_avoid d (hU i hi)
  rw [Finset.prod_congr rfl hprod, Finset.mul_sum]
  clear he hC hprob C hprod
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih (fun i hi ↦ hU i (Finset.mem_cons.mpr (Or.inr hi))),
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

end OrchardChecks


open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace OrchardTiling

abbrev Grid := ℕ × ℕ
abbrev Mark := unitInterval × unitInterval
abbrev Coordinates := ℝ × ℝ

def cellOffset (i : Grid) (a : Mark) : Coordinates :=
  ((i.1 : ℝ) + a.1, (i.2 : ℝ) + a.2)

def tile (i : Grid) : Set Coordinates :=
  Ico (i.1 : ℝ) ((i.1 : ℝ) + 1) ×ˢ Ico (i.2 : ℝ) ((i.2 : ℝ) + 1)

def quadrant : Set Coordinates := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)

theorem measurableSet_tile (i : Grid) : MeasurableSet (tile i) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem measurableSet_quadrant : MeasurableSet quadrant := by
  exact measurableSet_Ici.prod measurableSet_Ici

theorem offset_axis (i : ℕ) : MeasurePreserving (fun a : unitInterval ↦ (i : ℝ) + (a : ℝ))
    volume ((volume : Measure ℝ).restrict (Ico i ((i : ℝ) + 1))) := by
  let f : ℝ → ℝ := fun a ↦ (i : ℝ) + a
  have hf : MeasurePreserving f volume volume := measurePreserving_add_left volume (i : ℝ)
  have he : f ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1) = unitInterval := by
    ext x
    change ((i : ℝ) ≤ (i : ℝ) + x ∧ (i : ℝ) + x ≤ (i : ℝ) + 1) ↔ (0 ≤ x ∧ x ≤ 1)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hv : (Icc (i : ℝ) ((i : ℝ) + 1)) =ᵐ[(volume : Measure ℝ)]
      Ico (i : ℝ) ((i : ℝ) + 1) := by
    have hneq : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (i : ℝ) + 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hneq] with x hx
    apply propext
    change ((i : ℝ) ≤ x ∧ x ≤ (i : ℝ) + 1) ↔ (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1
    exact and_congr_right fun _ ↦ ⟨fun h ↦ lt_of_le_of_ne h hx, le_of_lt⟩
  have hmain := hf.restrict_preimage (s := Icc (i : ℝ) ((i : ℝ) + 1)) measurableSet_Icc
  rw [he, Measure.restrict_congr_set hv] at hmain
  exact hmain.comp unitInterval.measurePreserving_coe

theorem measurePreserving_cellOffset (i : Grid) :
    MeasurePreserving (cellOffset i) volume ((volume : Measure Coordinates).restrict (tile i)) := by
  have h := (offset_axis i.1).prod (offset_axis i.2)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
  exact h

theorem mem_tile_iff_floor {i : Grid} {x : Coordinates} :
    x ∈ tile i ↔ (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ (⌊x.1⌋₊, ⌊x.2⌋₊) = i := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx₁ : 0 ≤ x.1 := (Nat.cast_nonneg _).trans h₁.1
    have hx₂ : 0 ≤ x.2 := (Nat.cast_nonneg _).trans h₂.1
    exact ⟨⟨hx₁,hx₂⟩, Prod.ext ((Nat.floor_eq_iff hx₁).mpr h₁) ((Nat.floor_eq_iff hx₂).mpr h₂)⟩
  · rintro ⟨⟨hx₁,hx₂⟩, h⟩
    exact ⟨(Nat.floor_eq_iff hx₁).mp (congrArg Prod.fst h),
      (Nat.floor_eq_iff hx₂).mp (congrArg Prod.snd h)⟩

theorem iUnion_tile : (⋃ i : Grid, tile i) = quadrant := by
  ext x
  simp only [mem_iUnion, mem_tile_iff_floor]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

theorem tiles_disjoint : Pairwise (Function.onFun Disjoint tile) := by
  intro i j hij
  refine disjoint_left.mpr fun x hi hj ↦ hij ?_
  exact (mem_tile_iff_floor.mp hi).2.symm.trans (mem_tile_iff_floor.mp hj).2

theorem tiled_volume :
    Measure.sum (fun i : Grid ↦ (volume : Measure Coordinates).restrict (tile i)) =
      (volume : Measure Coordinates).restrict quadrant := by
  apply Measure.ext
  intro S hS
  rw [Measure.sum_apply _ hS, Measure.restrict_apply hS, ← iUnion_tile, inter_iUnion]
  have hdis : Pairwise (Function.onFun Disjoint fun i : Grid ↦ S ∩ tile i) := by
    intro i j hij
    exact (tiles_disjoint hij).mono inter_subset_right inter_subset_right
  rw [measure_iUnion hdis (fun i ↦ hS.inter (measurableSet_tile i))]
  simp_rw [Measure.restrict_apply hS]

end OrchardTiling

namespace OrchardTiling

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
open OMA.S_mo_334845

def avoids (B : Set Coordinates) : Set Orchard :=
  {ω | ∀ i : Grid, ∀ k < (ω i).1, cellOffset i ((ω i).2 k) ∉ B}

def Box (M : ℕ) : Set Coordinates :=
  Iic (M : ℝ) ×ˢ Iic (M : ℝ)

theorem global_void (d : ℝ≥0) {B : Set Coordinates} (hB : MeasurableSet B)
    (M : ℕ) (hbounded : B ⊆ Box M) :
    orchardLaw d (avoids B) =
      ENNReal.ofReal (Real.exp (-(d : ℝ) *
        ((volume : Measure Coordinates).restrict quadrant).real B)) := by
  let W : Grid → Set Mark := fun i ↦ cellOffset i ⁻¹' B
  let F : Finset Grid := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  have hW (i : Grid) : MeasurableSet (W i) := (measurePreserving_cellOffset i).measurable hB
  have hs (i : Grid) (hi : i ∉ F) : W i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hb := hbounded ha
    have h₁ : (i.1 : ℝ) ≤ (M : ℝ) := by
      have hb₁ : (i.1 : ℝ) + (a.1 : ℝ) ≤ M := hb.1
      linarith [a.1.property.1]
    have h₂ : (i.2 : ℝ) ≤ (M : ℝ) := by
      have hb₂ : (i.2 : ℝ) + (a.2 : ℝ) ≤ M := hb.2
      linarith [a.2.property.1]
    have hn₁ : i.1 ≤ M := by exact_mod_cast h₁
    have hn₂ : i.2 ≤ M := by exact_mod_cast h₂
    exact hi (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩)
  have he : avoids B = {ω : Orchard | ∀ i ∈ F, ∀ k < (ω i).1, (ω i).2 k ∉ W i} := by
    ext ω
    change (∀ i : Grid, ∀ k < (ω i).1, (ω i).2 k ∉ W i) ↔
      (∀ i ∈ F, ∀ k < (ω i).1, (ω i).2 k ∉ W i)
    constructor
    · exact fun h i _ ↦ h i
    · intro h i k hk
      by_cases hi : i ∈ F
      · exact h i hi k hk
      · rw [hs i hi]
        exact notMem_empty _
  have hvol (i : Grid) : (volume : Measure Mark) (W i) =
      ((volume : Measure Coordinates).restrict (tile i)) B :=
    (measurePreserving_cellOffset i).measure_preimage hB.nullMeasurableSet
  have hsum : (∑ i ∈ F, (volume : Measure Mark) (W i)) =
      ((volume : Measure Coordinates).restrict quadrant) B := by
    rw [← tiled_volume, Measure.sum_apply _ hB]
    simp_rw [← hvol]
    exact (tsum_eq_sum (s := F) fun i hi ↦ by rw [hs i hi, measure_empty]).symm
  rw [he, OrchardChecks.orchard_avoid d F W (fun i _ ↦ hW i), measureReal_def, ← hsum,
    ENNReal.toReal_sum]
  exact fun i _ ↦ measure_ne_top _ _

end OrchardTiling


open MeasureTheory Set Matrix
open scoped ENNReal
open OMA.S_mo_334845

namespace OrchardFrame

abbrev Coord := ℝ × ℝ

def vec (u : Coord) : Plane := !₂[u.1, u.2]

def pair (p : Plane) : Coord := (p 0, p 1)

theorem vec_pair (p : Plane) : vec (pair p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem pair_vec (u : Coord) : pair (vec u) = u := Prod.ext rfl rfl

theorem dist_vec_sq (p q : Coord) :
    dist (vec p) (vec q) ^ 2 = (p.1 - q.1)^2 + (p.2 - q.2)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rfl

noncomputable def world (r s θ : ℝ) (p : Coord) : Coord :=
  (((s / r) * p.1) * Real.cos θ - (r * p.2) * Real.sin θ,
   ((s / r) * p.1) * Real.sin θ + (r * p.2) * Real.cos θ)

noncomputable def normal (r s θ : ℝ) (p : Coord) : Coord :=
  ((r / s) * (p.1 * Real.cos θ + p.2 * Real.sin θ),
   (1 / r) * (p.2 * Real.cos θ - p.1 * Real.sin θ))

theorem world_at_center (r s θ : ℝ) :
    world r s θ (1, 0) = ((s / r) * Real.cos θ, (s / r) * Real.sin θ) := by
  simp [world]

theorem world_normal {r s θ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (p : Coord) :
    world r s θ (normal r s θ p) = p := by
  have he : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  apply Prod.ext
  · change (s / r * (r / s * (p.1 * Real.cos θ + p.2 * Real.sin θ))) * Real.cos θ -
      (r * (1 / r * (p.2 * Real.cos θ - p.1 * Real.sin θ))) * Real.sin θ = p.1
    field_simp
    linear_combination p.1 * he
  · change (s / r * (r / s * (p.1 * Real.cos θ + p.2 * Real.sin θ))) * Real.sin θ +
      (r * (1 / r * (p.2 * Real.cos θ - p.1 * Real.sin θ))) * Real.cos θ = p.2
    field_simp
    linear_combination p.2 * he

theorem normal_world {r s θ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (p : Coord) :
    normal r s θ (world r s θ p) = p := by
  have he : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  apply Prod.ext
  · dsimp [normal, world]
    field_simp
    linear_combination s * p.1 * he
  · dsimp [normal, world]
    field_simp
    linear_combination r ^ 2 * p.2 * he

theorem dist_world_sq {r s θ : ℝ} (hr : r ≠ 0) (_hs : s ≠ 0) (p q : Coord) :
    dist (vec (world r s θ p)) (vec (world r s θ q)) ^ 2 =
      r ^ 2 * (((p.1 - q.1) / (r ^ 2 / s)) ^ 2 + (p.2 - q.2) ^ 2) := by
  have hrot (a b : ℝ) :
      (a * Real.cos θ - b * Real.sin θ)^2 + (a * Real.sin θ + b * Real.cos θ)^2 =
        a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [dist_vec_sq]
  have h₁ : (world r s θ p).1 - (world r s θ q).1 =
      ((s / r) * (p.1 - q.1)) * Real.cos θ - (r * (p.2 - q.2)) * Real.sin θ := by
    simp only [world]
    ring
  have h₂ : (world r s θ p).2 - (world r s θ q).2 =
      ((s / r) * (p.1 - q.1)) * Real.sin θ + (r * (p.2 - q.2)) * Real.cos θ := by
    simp only [world]
    ring
  rw [h₁, h₂, hrot]
  field_simp

theorem smul_vec_world (r s θ t : ℝ) (p : Coord) :
    t • vec (world r s θ p) = vec (world r s θ (t * p.1, t * p.2)) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change t * (((s / r) * p.1) * Real.cos θ - (r * p.2) * Real.sin θ) =
      ((s / r) * (t * p.1)) * Real.cos θ - (r * (t * p.2)) * Real.sin θ
    ring
  · change t * (((s / r) * p.1) * Real.sin θ + (r * p.2) * Real.cos θ) =
      ((s / r) * (t * p.1)) * Real.sin θ + (r * (t * p.2)) * Real.cos θ
    ring


noncomputable def worldMatrix (r s θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(s / r) * Real.cos θ, -r * Real.sin θ;
     (s / r) * Real.sin θ, r * Real.cos θ]

theorem worldMatrix_det {r s θ : ℝ} (hr : r ≠ 0) :
    (worldMatrix r s θ).det = s := by
  rw [Matrix.det_fin_two]
  simp [worldMatrix]
  field_simp
  linear_combination s * Real.cos_sq_add_sin_sq θ

theorem world_map_volume {r s θ : ℝ} (hr : r ≠ 0) (hs : 0 < s) :
    Measure.map (world r s θ) (volume : Measure Coord) =
      ENNReal.ofReal s⁻¹ • (volume : Measure Coord) := by
  let M := worldMatrix r s θ
  let T := Matrix.toLin' M
  let e : (Fin 2 → ℝ) ≃ᵐ Coord := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e (volume : Measure (Fin 2 → ℝ)) (volume : Measure Coord) :=
    volume_preserving_finTwoArrow ℝ
  have ht : LinearMap.det T = s := (LinearMap.det_toLin' M).trans (worldMatrix_det hr)
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (Fin 2 → ℝ))) (f := T) (ht ▸ hs.ne')
  rw [ht, abs_of_pos (inv_pos.mpr hs)] at hmap
  have hw : world r s θ = e ∘ T ∘ e.symm := by
    funext p
    apply Prod.ext
    · simp [e, T, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, worldMatrix, world]
      ring
    · simp [e, T, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, worldMatrix, world]
      ring
  rw [hw, ← Measure.map_map e.measurable (T.continuous_of_finiteDimensional.measurable.comp e.symm.measurable),
    ← Measure.map_map T.continuous_of_finiteDimensional.measurable e.symm.measurable, he.symm.map_eq,
    hmap, Measure.map_smul, he.map_eq]

noncomputable def worldEquiv {r s θ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : Coord ≃ᵐ Coord where
  toFun := world r s θ
  invFun := normal r s θ
  left_inv := normal_world hr hs
  right_inv := world_normal hr hs
  measurable_toFun := by change Measurable (world r s θ); unfold world; fun_prop
  measurable_invFun := by change Measurable (normal r s θ); unfold normal; fun_prop

theorem world_real_area {r s θ : ℝ} (hr : r ≠ 0) (hs : 0 < s)
    {B : Set Coord} (hB : MeasurableSet B) :
    (volume : Measure Coord).real (world r s θ '' B) = s * (volume : Measure Coord).real B := by
  let e := worldEquiv (θ := θ) hr hs.ne'
  have hm : MeasurableSet (e '' B) := e.measurableEmbedding.measurableSet_image.mpr hB
  have he : e ⁻¹' (e '' B) = B := e.injective.preimage_image B
  have h := congrArg (fun m : Measure Coord ↦ m (e '' B)) (world_map_volume (θ := θ) hr hs)
  change Measure.map e volume (e '' B) = (ENNReal.ofReal s⁻¹ • (volume : Measure Coord)) (e '' B) at h
  rw [Measure.map_apply e.measurable hm, he, Measure.smul_apply, smul_eq_mul] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
  change volume.real B = s⁻¹ * volume.real (e '' B) at h'
  change volume.real (e '' B) = s * volume.real B
  rw [h', ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end OrchardFrame

namespace OrchardFrame

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_334845 OrchardTiling

def observed (ω : Orchard) : Set Coord :=
  {x | ∃ i : Grid, ∃ k < (ω i).1, cellOffset i ((ω i).2 k) = x}

noncomputable def normalizedObs (r s θ : ℝ) (ω : Orchard) : Set Coord :=
  normal r s θ '' observed ω

theorem observed_eq (ω : Orchard) :
    observed ω = pair '' {p : Plane | ∃ t, IsTree ω t ∧ center ω t = p} := by
  ext x
  constructor
  · rintro ⟨i, k, hk, rfl⟩
    exact ⟨center ω (i.1,i.2,k), ⟨(i.1,i.2,k), hk, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(t.1,t.2.1), t.2.2, ht, rfl⟩

theorem measurable_avoids {B : Set Coord} (hB : MeasurableSet B) :
    MeasurableSet (avoids B) := by
  have he : avoids B =
      ⋂ i : Grid, ⋂ k : ℕ, {ω : Orchard | ¬ k < (ω i).1 ∨ cellOffset i ((ω i).2 k) ∉ B} := by
    ext ω
    simp only [avoids, mem_iInter, mem_ofPred_eq, or_iff_not_imp_left, not_not]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro k
  have hA : MeasurableSet {ω : Orchard | k < (ω i).1} :=
    ((measurable_pi_apply i).fst) measurableSet_Ioi
  have hT : Measurable (fun ω : Orchard ↦ cellOffset i ((ω i).2 k)) :=
    (measurePreserving_cellOffset i).measurable.comp
      ((measurable_pi_apply k).comp (measurable_pi_apply i).snd)
  exact hA.compl.union (hT hB).compl

theorem avoid_normalized_eq {r s θ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (B : Set Coord) :
    {ω | Disjoint (normalizedObs r s θ ω) B} = avoids (world r s θ '' B) := by
  ext ω
  constructor
  · intro h
    rintro i k hk ⟨z, hz, he⟩
    have hobs : normal r s θ (cellOffset i ((ω i).2 k)) ∈ normalizedObs r s θ ω :=
      mem_image_of_mem _ ⟨i, k, hk, rfl⟩
    rw [← he, normal_world hr hs] at hobs
    exact Set.disjoint_left.mp h hobs hz
  · intro h
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, ⟨i,k,hk,rfl⟩, rfl⟩ hB
    exact h i k hk ⟨_, hB, world_normal hr hs _⟩

theorem normalized_void_area {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (d : ℝ≥0) (H : ℝ) {B : Set Coord} (hB : MeasurableSet B)
    (hbounded : ∀ p ∈ B, |p.1| ≤ H ∧ |p.2| ≤ H)
    (hquad : world r s θ '' B ⊆ quadrant) :
    (orchardLaw d).real {ω | Disjoint (normalizedObs r s θ ω) B} =
      Real.exp (-((d : ℝ) * s) * (volume : Measure Coord).real B) := by
  let e := worldEquiv (θ := θ) hr.ne' hs.ne'
  have hm : MeasurableSet (world r s θ '' B) := e.measurableEmbedding.measurableSet_image.mpr hB
  obtain ⟨M, hM⟩ := exists_nat_gt ((s/r) * H + r * H)
  have hb : world r s θ '' B ⊆ Box M := by
    rintro _ ⟨p, hp, rfl⟩
    have hh := hbounded p hp
    have hcp : |(s / r * p.1) * Real.cos θ| ≤ (s / r) * H := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hs.le hr.le)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)).trans
        (mul_le_mul_of_nonneg_left hh.1 (by positivity))
    have hsp : |(s / r * p.1) * Real.sin θ| ≤ (s / r) * H := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hs.le hr.le)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)).trans
        (mul_le_mul_of_nonneg_left hh.1 (by positivity))
    have hcy : |(r * p.2) * Real.cos θ| ≤ r * H := by
      rw [abs_mul, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)).trans
        (mul_le_mul_of_nonneg_left hh.2 hr.le)
    have hsy : |(r * p.2) * Real.sin θ| ≤ r * H := by
      rw [abs_mul, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)).trans
        (mul_le_mul_of_nonneg_left hh.2 hr.le)
    change (s/r * p.1) * Real.cos θ - (r*p.2) * Real.sin θ ≤ (M : ℝ) ∧
      (s/r * p.1) * Real.sin θ + (r*p.2) * Real.cos θ ≤ (M : ℝ)
    exact ⟨by linarith [le_abs_self ((s / r * p.1) * Real.cos θ),
      neg_le_abs ((r * p.2) * Real.sin θ)],
      by linarith [le_abs_self ((s / r * p.1) * Real.sin θ),
      le_abs_self ((r * p.2) * Real.cos θ)]⟩
  rw [avoid_normalized_eq hr.ne' hs.ne', measureReal_def, global_void d hm M hb,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, measureReal_def, Measure.restrict_apply hm,
    inter_eq_left.mpr hquad, ← measureReal_def, world_real_area hr.ne' hs hB]
  congr 1
  ring

theorem normalized_void_measurable {r s θ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    {B : Set Coord} (hB : MeasurableSet B) :
    MeasurableSet {ω | Disjoint (normalizedObs r s θ ω) B} := by
  rw [avoid_normalized_eq hr hs]
  exact measurable_avoids ((worldEquiv (θ := θ) hr hs).measurableEmbedding.measurableSet_image.mpr hB)

end OrchardFrame


open MeasureTheory Set
open scoped ENNReal

namespace OrchardChecks

def strip (l u h a : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo l u ∧ p.2 ∈ Ioo (a * p.1 - h) (a * p.1 + h)}

theorem measurableSet_strip (l u h a : ℝ) : MeasurableSet (strip l u h a) := by
  have hl : Measurable fun p : ℝ × ℝ ↦ a * p.1 - h := by fun_prop
  have hu : Measurable fun p : ℝ × ℝ ↦ a * p.1 + h := by fun_prop
  exact (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt hl measurable_snd).inter (measurableSet_lt measurable_snd hu))

theorem strip_slice (l u h a b : ℝ) (hl : 0 ≤ l) (hab : a ≤ b)
    (hw : (b - a) * u < 2 * h) {x : ℝ} (hx : x ∈ Ioo l u) :
    Prod.mk x ⁻¹' (strip l u h a ∪ strip l u h b) =
      Ioo (a * x - h) (b * x + h) := by
  have hax : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab (hl.trans hx.1.le)
  have hov : b * x - h < a * x + h := by
    have hh := mul_le_mul_of_nonneg_left hx.2.le (sub_nonneg.mpr hab)
    nlinarith only [hh, hw]
  ext y
  change ((x ∈ Ioo l u ∧ y ∈ Ioo (a * x - h) (a * x + h)) ∨
      (x ∈ Ioo l u ∧ y ∈ Ioo (b * x - h) (b * x + h))) ↔
    y ∈ Ioo (a * x - h) (b * x + h)
  simp only [hx, true_and, mem_Ioo]
  constructor
  · rintro (⟨ha, ha'⟩ | ⟨hb, hb'⟩) <;> constructor <;> linarith
  · rintro ⟨ha, hb⟩
    by_cases hy : y < a * x + h
    · exact Or.inl ⟨ha, hy⟩
    · exact Or.inr ⟨lt_of_lt_of_le hov (le_of_not_gt hy), hb⟩

theorem strip_union_real_area (l u h a b : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hh : 0 < h) (hab : a ≤ b) (hw : (b - a) * u < 2 * h) :
    (volume : Measure (ℝ × ℝ)).real (strip l u h a ∪ strip l u h b) =
      2 * h * (u - l) + (b - a) * (u ^ 2 - l ^ 2) / 2 := by
  let f : ℝ → ℝ := fun x ↦ 2 * h + (b - a) * x
  have hmeas : Measurable f := by fun_prop
  have hfn {x : ℝ} (hx : x ∈ Ioo l u) : 0 ≤ f x := by
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hab) (hl.trans hx.1.le))
  have hs (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' (strip l u h a ∪ strip l u h b)) =
      (Ioo l u).indicator (fun y ↦ ENNReal.ofReal (f y)) x := by
    by_cases hx : x ∈ Ioo l u
    · rw [strip_slice l u h a b hl hab hw hx, Real.volume_Ioo, indicator_of_mem hx]
      congr 1
      dsimp [f]
      ring
    · have he : Prod.mk x ⁻¹' (strip l u h a ∪ strip l u h b) = ∅ := by
        ext y
        change ((x ∈ Ioo l u ∧ _) ∨ (x ∈ Ioo l u ∧ _)) ↔ y ∈ (∅ : Set ℝ)
        simp only [hx, false_and, or_self, mem_empty_iff_false]
      rw [he, measure_empty, indicator_of_notMem hx]
  rw [measureReal_def, Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_strip l u h a).union (measurableSet_strip l u h b))]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ioo, ← integral_toReal hmeas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have he : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo l u),
      (ENNReal.ofReal (f x)).toReal = f x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ ENNReal.toReal_ofReal (hfn hx)
  rw [integral_congr_ae he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu]
  have h₁ : IntervalIntegrable (fun _ : ℝ ↦ 2 * h) volume l u := continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ (b - a) * x) volume l u :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [show f = fun x ↦ 2 * h + (b - a) * x by rfl, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem strip_real_area (l u h a : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hh : 0 < h) :
    (volume : Measure (ℝ × ℝ)).real (strip l u h a) = 2 * h * (u - l) := by
  simpa using strip_union_real_area l u h a a hl hlu hh le_rfl (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hh)

end OrchardChecks


open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace OrchardChecks

def seen {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | ∃ i ≤ n, ω ∈ E i}

theorem seen_zero {Ω : Type*} (E : ℕ → Set Ω) : seen E 0 = E 0 := by
  ext ω
  simp [seen]

theorem seen_succ {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) :
    seen E (n + 1) = seen E n ∪ E (n + 1) := by
  ext ω
  change (∃ i ≤ n + 1, ω ∈ E i) ↔ (∃ i ≤ n, ω ∈ E i) ∨ ω ∈ E (n + 1)
  constructor
  · rintro ⟨i, hi, hw⟩
    by_cases hij : i ≤ n
    · exact Or.inl ⟨i, hij, hw⟩
    · have : i = n + 1 := by omega
      exact Or.inr (this ▸ hw)
  · rintro (⟨i, hi, hw⟩ | hw)
    · exact ⟨i, by omega, hw⟩
    · exact ⟨n + 1, le_rfl, hw⟩

theorem seen_inter_succ {Ω : Type*} (E : ℕ → Set Ω)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → E i ∩ E k ⊆ E j) (n : ℕ) :
    seen E n ∩ E (n + 1) = E n ∩ E (n + 1) := by
  ext ω
  change (∃ i ≤ n, ω ∈ E i) ∧ ω ∈ E (n + 1) ↔ ω ∈ E n ∧ ω ∈ E (n + 1)
  exact ⟨fun ⟨⟨i, hi, hwi⟩, hwk⟩ ↦ ⟨hinterval i n (n + 1) hi (by omega) ⟨hwi, hwk⟩, hwk⟩,
    fun ⟨hwn, hwk⟩ ↦ ⟨⟨n, le_rfl, hwn⟩, hwk⟩⟩

theorem measureReal_seen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → E i ∩ E k ⊆ E j) (n : ℕ) :
    μ.real (seen E n) = μ.real (E 0) +
      ∑ i ∈ Finset.range n, (μ.real (E (i + 1)) - μ.real (E i ∩ E (i + 1))) := by
  induction n with
  | zero => simp [seen_zero]
  | succ n ih =>
      have hu := measureReal_union_add_inter (μ := μ) (s := seen E n) (hE (n + 1))
      rw [← seen_succ, seen_inter_succ E hinterval, ih] at hu
      rw [Finset.sum_range_succ]
      linarith

/-- When the extreme strips miss every obstacle, all intermediate strips do too.
The assumption on longitudinal range makes each blocked parameter interval
wider as the full range of candidate parameters. -/
theorem clear_strip_between {ℓ h x a b c y : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) (hbc : b ≤ c)
    (hw : (c - a) * x < 2 * h) :
    (¬ (ℓ < x ∧ |y - a * x| < h)) →
    (¬ (ℓ < x ∧ |y - c * x| < h)) →
    (¬ (ℓ < x ∧ |y - b * x| < h)) := by
  rintro ha hc ⟨hl, hb⟩
  have ha' : h ≤ |y - a * x| := le_of_not_gt fun h ↦ ha ⟨hl, h⟩
  have hc' : h ≤ |y - c * x| := le_of_not_gt fun h ↦ hc ⟨hl, h⟩
  rw [le_abs] at ha' hc'
  rw [abs_lt] at hb
  have hab' := mul_le_mul_of_nonneg_right hab hx
  have hbc' := mul_le_mul_of_nonneg_right hbc hx
  rcases ha' with ha' | ha' <;> rcases hc' with hc' | hc' <;> nlinarith only [ha', hc', hb.1, hb.2, hab', hbc', hw]

end OrchardChecks

namespace OrchardChecks

open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal

def stripAvoid {Ω : Type*} (obstacles : Ω → Set (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : Set Ω :=
  {w | Disjoint (obstacles w) S}

theorem stripAvoid_inter {Ω : Type*} (obstacles : Ω → Set (ℝ × ℝ)) (A B : Set (ℝ × ℝ)) :
    stripAvoid obstacles A ∩ stripAvoid obstacles B = stripAvoid obstacles (A ∪ B) := by
  ext w
  exact disjoint_union_right.symm

theorem stripAvoid_between {Ω : Type*} (obstacles : Ω → Set (ℝ × ℝ))
    {l u h a b c : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hbc : b ≤ c)
    (hw : (c - a) * u < 2 * h) :
    stripAvoid obstacles (strip l u h a) ∩ stripAvoid obstacles (strip l u h c) ⊆
      stripAvoid obstacles (strip l u h b) := by
  rintro w ⟨h₁, h₂⟩
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hxmem : x.1 ∈ Ioo l u := hx'.1
  have hwidth : (c - a) * x.1 < 2 * h :=
    (mul_le_mul_of_nonneg_left hxmem.2.le (sub_nonneg.mpr (hab.trans hbc))).trans_lt hw
  have not_block (t : ℝ) (ht : Disjoint (obstacles w) (strip l u h t)) :
      ¬ (l < x.1 ∧ |x.2 - t * x.1| < h) := by
    rintro ⟨_, hu⟩
    rw [abs_lt] at hu
    exact Set.disjoint_left.mp ht hx ⟨hxmem, by constructor <;> linarith [hu.1, hu.2]⟩
  have hcontra := clear_strip_between (hl.trans hxmem.1.le) hab hbc hwidth
    (not_block a h₁) (not_block c h₂)
  refine hcontra ⟨hxmem.1, ?_⟩
  rw [abs_lt]
  have hends : b * x.1 - h < x.2 ∧ x.2 < b * x.1 + h := hx'.2
  constructor <;> linarith [hends.1, hends.2]

theorem mesh_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (O : Ω → Set (ℝ × ℝ))
    (hM : ∀ B, MeasurableSet B → MeasurableSet (stripAvoid O B))
    (Q : Set (ℝ × ℝ))
    (hV : ∀ B, MeasurableSet B → B ⊆ Q → μ.real (stripAvoid O B) =
      Real.exp (-d * (volume : Measure (ℝ × ℝ)).real B))
    (l u h A : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hh : 0 < h) (hA : 0 ≤ A)
    (hQ : ∀ a ∈ Icc (-A) A, strip l u h a ⊆ Q)
    (hw : (2 * A) * u < 2 * h) (n : ℕ) (hn : n ≠ 0) :
    μ.real (seen (fun k ↦ stripAvoid O (strip l u h (-A + 2 * A * min (k : ℝ) n / n))) n) =
      Real.exp (-d * (2 * h * (u - l))) *
        (1 + (n : ℝ) * (1 - Real.exp (-d * (A * (u ^ 2 - l ^ 2)) / n))) := by
  let a : ℕ → ℝ := fun k ↦ -A + 2 * A * min (k : ℝ) n / n
  let E : ℕ → Set Ω := fun k ↦ stripAvoid O (strip l u h (a k))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha₁ (k : ℕ) : -A ≤ a k := by
    exact le_add_of_nonneg_right (by
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA)
        (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hn'.le)
  have ha₂ (k : ℕ) : a k ≤ A := by
    have hm : min (k : ℝ) n ≤ n := min_le_right _ _
    dsimp [a]
    have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA)
    have hd : 2 * A * min (k : ℝ) n / n ≤ 2 * A := (div_le_iff₀ hn').mpr hmul
    linarith
  have ham : Monotone a := by
    intro k j hkj
    dsimp [a]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hn'.le
    exact mul_le_mul_of_nonneg_left (min_le_min_right _ (Nat.cast_le.mpr hkj)) (by positivity)
  have hw' {i k : ℕ} : (a k - a i) * u < 2 * h := by
    have hdiff : a k - a i ≤ 2 * A := by linarith [ha₂ k, ha₁ i]
    exact (mul_le_mul_of_nonneg_right hdiff (hl.trans hlu)).trans_lt hw
  have hint : ∀ i j k, i ≤ j → j ≤ k → E i ∩ E k ⊆ E j :=
    fun i j k hij hjk ↦ stripAvoid_between O hl (ham hij) (ham hjk) hw'
  have hv (k : ℕ) : μ.real (E k) = Real.exp (-d * (2 * h * (u - l))) := by
    change μ.real (stripAvoid O (strip l u h (a k))) = _
    rw [hV _ (measurableSet_strip _ _ _ _) (hQ _ ⟨ha₁ k, ha₂ k⟩), strip_real_area _ _ _ _ hl hlu hh]
  change μ.real (seen E n) = _
  rw [measureReal_seen _ E (fun i ↦ hM _ (measurableSet_strip _ _ _ _)) hint, hv]
  have hv₂ (k : ℕ) (hk : k ∈ Finset.range n) :
      μ.real (E (k + 1)) - μ.real (E k ∩ E (k + 1)) =
        Real.exp (-d * (2 * h * (u - l))) *
          (1 - Real.exp (-d * (A * (u ^ 2 - l ^ 2)) / n)) := by
    have hkn := Finset.mem_range.mp hk
    have hlk : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn.le
    have hln : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hkn
    have had : a (k + 1) - a k = 2 * A / n := by
      dsimp [a]
      rw [min_eq_left hlk, min_eq_left hln, Nat.cast_succ]
      ring
    rw [show E k ∩ E (k + 1) = stripAvoid O (strip l u h (a k) ∪ strip l u h (a (k + 1)))
        from stripAvoid_inter _ _ _, hv,
      hV _ ((measurableSet_strip _ _ _ _).union (measurableSet_strip _ _ _ _))
        (union_subset (hQ _ ⟨ha₁ k, ha₂ k⟩) (hQ _ ⟨ha₁ (k + 1), ha₂ (k + 1)⟩)),
      strip_union_real_area _ _ _ _ _ hl hlu hh (ham (Nat.le_succ k)) hw', had]
    rw [show -d * (2 * h * (u - l) + (2 * A / n) * (u ^ 2 - l ^ 2) / 2) =
        -d * (2 * h * (u - l)) + -d * (A * (u ^ 2 - l ^ 2)) / n by ring, Real.exp_add]
    ring
  rw [Finset.sum_congr rfl hv₂]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end OrchardChecks


open Set

namespace OrchardChecks

/-- Squared distance from a center to a candidate ray point in coordinates in which
the target radius and the target's axial coordinate are both rescaled to one. -/
noncomputable def gapSq (k a x y t : ℝ) : ℝ :=
  ((x - t) / k) ^ 2 + (y - a * t) ^ 2

theorem obstacle_bounds {k a x y t : ℝ} (hk : 0 < k) (h : gapSq k a x y t < 1) :
    |x - t| < k ∧ |y - a * x| < 1 + |a| * k := by
  have hx : |(x - t) / k| < 1 := by
    dsimp [gapSq] at h
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (y - a * t)]
  have hu : |x - t| < k := by
    rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk, one_mul] at hx
    exact hx
  have hy : |y - a * t| < 1 := by
    dsimp [gapSq] at h
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg ((x - t) / k)]
  refine ⟨hu, ?_⟩
  calc
    _ = |(y - a * t) + a * (t - x)| := by congr 1; ring
    _ ≤ |y - a * t| + |a * (t - x)| := abs_add_le _ _
    _ < 1 + |a| * k := by
      rw [abs_mul, abs_sub_comm t x]
      exact add_lt_add_of_lt_of_le hy (mul_le_mul_of_nonneg_left hu.le (abs_nonneg a))

theorem obstacle_of_slice {k a x y : ℝ} (h : |y - a * x| < 1) :
    gapSq k a x y x < 1 := by
  rw [abs_lt] at h
  simp only [gapSq, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add]
  nlinarith [mul_pos (show 0 < 1 - (y - a * x) by linarith) (show 0 < 1 + (y - a * x) by linarith)]

theorem target_endpoint_bounds {k a t : ℝ} (hk : 0 < k) (h : gapSq k a 1 0 t = 1) :
    |1 - t| ≤ k ∧ |a * t| ≤ 1 := by
  have hx : |(1 - t) / k| ≤ 1 := by
    dsimp [gapSq] at h
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (0 - a * t)]
  have hy : |a * t| ≤ 1 := by
    dsimp [gapSq] at h
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((1 - t) / k)]
  rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, one_mul] at hx
  exact ⟨hx, hy⟩

theorem first_target_endpoint {k a : ℝ} (hk : 0 < k) (hk' : k < 1) (ha : |a| < 1) :
    ∃ t ∈ Icc (1 - k) 1, gapSq k a 1 0 t = 1 ∧
      ∀ u ∈ Icc 0 t, 1 ≤ gapSq k a 1 0 u := by
  let f : ℝ → ℝ := gapSq k a 1 0
  have hc : Continuous f := by
    unfold f gapSq
    fun_prop
  have h0 : 1 < f 0 := by
    have hk'' : 1 < 1 / k := (lt_div_iff₀ hk).2 (by linarith)
    dsimp [f, gapSq]
    nlinarith only [hk'', sq_nonneg (0 - a * 0)]
  have h1 : f 1 < 1 := by
    simp only [f, gapSq, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add, mul_one, zero_sub, neg_sq]
    rw [abs_lt] at ha
    nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 + a by linarith)]
  let S := Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic 1
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  obtain ⟨t, ht, hmin⟩ := hs.exists_isMinOn ⟨1, ⟨by simp, h1.le⟩⟩ continuous_id.continuousOn
  have hft : f t = 1 := by
    apply le_antisymm ht.2
    by_contra! he
    have ht' : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm fun h ↦ (not_lt_of_ge ht.2) (h ▸ h0))
    obtain ⟨v, hv, hvf⟩ :=
      (isPreconnected_Icc (a := (0 : ℝ)) (b := t)).intermediate_value
        (right_mem_Icc.mpr ht'.le) (left_mem_Icc.mpr ht'.le) hc.continuousOn (show 1 ∈ Icc (f t) (f 0) from ⟨he.le, h0.le⟩)
    have hv' : v ∈ S := ⟨⟨hv.1, hv.2.trans ht.1.2⟩, hvf.le⟩
    have heq := le_antisymm hv.2 (hmin hv')
    exact he.ne (heq ▸ hvf)
  have hb := (target_endpoint_bounds hk hft).1
  refine ⟨t, ⟨?_, ht.1.2⟩, hft, fun u hu ↦ ?_⟩
  · rw [abs_le] at hb
    linarith [hb.2]
  · by_contra! hfu
    have hu' : u ∈ S := ⟨⟨hu.1, hu.2.trans ht.1.2⟩, hfu.le⟩
    have heq := le_antisymm hu.2 (hmin hu')
    exact hfu.ne (heq ▸ hft)

end OrchardChecks

namespace OrchardChecks

open MeasureTheory Set
open OMA.S_mo_334845
open OrchardFrame

def normalizedVisible (k : ℝ) (S : Set Coord) : Prop :=
  ∃ a t : ℝ, 0 < t ∧ gapSq k a 1 0 t = 1 ∧
    (∀ u ∈ Icc 0 t, 1 ≤ gapSq k a 1 0 u) ∧
    (∀ z ∈ S, ∀ u ∈ Icc 0 t, 1 ≤ gapSq k a z.1 z.2 u)

private theorem ray_distance {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s) (a u : ℝ) (z : Coord) :
    dist (vec (world r s θ (u, a * u))) (vec (world r s θ z)) ^ 2 =
      r ^ 2 * gapSq (r ^ 2 / s) a z.1 z.2 u := by
  rw [dist_comm, dist_world_sq hr.ne' hs.ne']
  rfl

theorem insertion_world {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s) (hk : r ^ 2 / s < 1)
    (ω : Orchard) :
    insertedVisible ω r (vec (world r s θ (1, 0))) ↔
      normalizedVisible (r ^ 2 / s) (normal r s θ '' (pair '' {z : Plane |
        ∃ t, IsTree ω t ∧ center ω t = z})) := by
  let k := r ^ 2 / s
  have hk' : 0 < k := by dsimp [k]; positivity
  have hseg (a t u : ℝ) (ht : 0 < t) :
      vec (world r s θ (u, a * u)) ∈ segment ℝ (0 : Plane) (vec (world r s θ (t, a * t))) ↔
      u ∈ Icc 0 t := by
    rw [segment_eq_image]
    simp only [smul_zero, zero_add]
    constructor
    · rintro ⟨v, hv, he⟩
      change v • _ = _ at he
      rw [smul_vec_world] at he
      have he' := congrArg (fun p ↦ (normal r s θ (pair p)).1) he
      simp only [pair_vec, normal_world hr.ne' hs.ne'] at he'
      change v * t = u at he'
      rw [← he']
      exact ⟨mul_nonneg hv.1 ht.le, mul_le_of_le_one_left ht.le hv.2⟩
    · intro h
      have hv : u / t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h.1 ht.le, (div_le_iff₀ ht).2 (by simpa using h.2)⟩
      refine ⟨u / t, hv, ?_⟩
      change (u / t) • _ = _
      rw [smul_vec_world]
      congr 2
      apply Prod.ext
      · exact div_mul_cancel₀ _ ht.ne'
      · rw [mul_left_comm, div_mul_cancel₀ _ ht.ne']
  have hparam (a t : ℝ) (ht : 0 < t) (p : Plane)
      (hp : p ∈ segment ℝ (0 : Plane) (vec (world r s θ (t, a * t)))) :
      ∃ u ∈ Icc 0 t, p = vec (world r s θ (u, a * u)) := by
    rw [segment_eq_image] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    simp only [smul_zero, zero_add]
    refine ⟨v * t, ⟨mul_nonneg hv.1 ht.le, mul_le_of_le_one_left ht.le hv.2⟩, ?_⟩
    rw [smul_vec_world, mul_left_comm v a]
  have hdist (a u : ℝ) (z : Coord) :
      r ≤ dist (vec (world r s θ (u, a * u))) (vec (world r s θ z)) ↔
        1 ≤ gapSq k a z.1 z.2 u := by
    rw [← sq_le_sq₀ hr.le dist_nonneg, ray_distance hr hs]
    exact (le_mul_iff_one_le_right (by positivity : 0 < r ^ 2))
  have hcenter (z : Plane) : vec (world r s θ (normal r s θ (pair z))) = z := by
    rw [world_normal hr.ne' hs.ne', vec_pair]
  unfold insertedVisible normalizedVisible
  constructor
  · rintro ⟨p, hp, hself, hclear⟩
    let τ := (normal r s θ (pair p)).1
    let v := (normal r s θ (pair p)).2
    have hp' : vec (world r s θ (τ, v)) = p := hcenter p
    have hsq : r ^ 2 * (((1 - τ) / k) ^ 2 + v ^ 2) = r ^ 2 := by
      have he := dist_world_sq (θ := θ) hr.ne' hs.ne' (1, 0) (τ, v)
      rw [hp', dist_comm _ p, hp] at he
      simpa only [Prod.fst, Prod.snd, zero_sub, neg_sq] using he.symm
    have hτ : 0 < τ := by
      have hEq : ((1 - τ) / k) ^ 2 + v ^ 2 = 1 := by
        exact mul_left_cancel₀ (by positivity : r ^ 2 ≠ 0) (by simpa using hsq)
      have hlt : (1 - τ) / k ≤ 1 := by nlinarith [sq_nonneg v]
      rw [div_le_iff₀ hk', one_mul] at hlt
      linarith
    let a := v / τ
    have hp'' : vec (world r s θ (τ, a * τ)) = p := by
      rw [show a * τ = v from div_mul_cancel₀ _ hτ.ne']
      exact hp'
    have hEq : gapSq k a 1 0 τ = 1 := by
      apply mul_left_cancel₀ (by positivity : r ^ 2 ≠ 0)
      rw [← ray_distance (θ := θ) hr hs a τ (1, 0), hp'', hp, mul_one]
    refine ⟨a, τ, hτ, hEq, ?_, ?_⟩
    · intro u hu
      apply (hdist a u (1,0)).mp
      apply hself
      rw [← hp'']
      exact (hseg a τ u hτ).mpr hu
    · rintro _ ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ u hu
      apply (hdist a u _).mp
      rw [hcenter]
      apply hclear t ht
      rw [← hp'']
      exact (hseg a τ u hτ).mpr hu
  · rintro ⟨a, t, ht, he, hself, hall⟩
    let p := vec (world r s θ (t, a * t))
    have he' : dist p (vec (world r s θ (1, 0))) ^ 2 = r ^ 2 := by
      rw [ray_distance hr hs, show gapSq (r ^ 2 / s) a 1 0 t = 1 from he, mul_one]
    refine ⟨p, by nlinarith [dist_nonneg (x := p) (y := vec (world r s θ (1, 0)))], ?_, ?_⟩
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := hparam a t ht q hq
      exact (hdist a u (1,0)).mpr (hself u hu)
    · intro j hj q hq
      obtain ⟨u, hu, rfl⟩ := hparam a t ht q hq
      have hz : normal r s θ (pair (center ω j)) ∈
          normal r s θ '' (pair '' {z : Plane | ∃ t, IsTree ω t ∧ center ω t = z}) :=
        ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      have hdist' := (hdist a u _).mpr (hall _ hz u hu)
      simpa only [hcenter] using hdist'


theorem normalized_lower {S : Set Coord} {k ε a : ℝ}
    (hk : 0 < k) (hkε : k < ε) (hε : ε < 1 / 2) (ha : |a| < 1)
    (hcore : ∀ z ∈ S, z.1 ∈ Ioo ε (1 - ε) → 1 + ε ≤ |z.2 - a * z.1|)
    (hends : ∀ z ∈ S, z.1 ∈ Ioo (-ε) (1 + ε) → z.1 ∉ Ioo ε (1 - ε) → 3 ≤ |z.2|) :
    normalizedVisible k S := by
  have hk' : k < 1 := by linarith
  obtain ⟨t, ht, htarget, hself⟩ := first_target_endpoint hk hk' ha
  refine ⟨a, t, by linarith [ht.1], htarget, hself, fun z hz u hu ↦ ?_⟩
  by_contra! hblock
  obtain ⟨hx, hy⟩ := obstacle_bounds hk hblock
  have hx' : z.1 ∈ Ioo (-ε) (1 + ε) := by
    rw [abs_lt] at hx
    exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2, ht.2]⟩
  have hax : |a| * k ≤ k := by nlinarith [mul_nonneg (show 0 ≤ 1 - |a| by linarith) hk.le]
  by_cases hc : z.1 ∈ Ioo ε (1 - ε)
  · linarith [hcore z hz hc]
  · have hu' : |z.1| < 1 + ε := by
      rw [abs_lt]
      exact ⟨by linarith [hx'.1], hx'.2⟩
    have hprod : |a| * |z.1| ≤ |z.1| := mul_le_of_le_one_left (abs_nonneg _) ha.le
    have hta : |z.2| ≤ |z.2 - a * z.1| + |a| * |z.1| := by
      rw [← abs_mul, ← show z.2 - a * z.1 + a * z.1 = z.2 by ring] at ⊢
      simpa using abs_add_le (z.2 - a * z.1) (a * z.1)
    linarith [hends z hz hx' hc]

theorem normalized_upper {S : Set Coord} {k ε : ℝ} (hk : 0 < k)
    (hkε : k < ε / 8) (hε : ε < 1 / 2) (h : normalizedVisible k S) :
    ∃ a : ℝ, |a| ≤ 1 + ε / 4 ∧
      ∀ b, |a - b| ≤ ε / 2 → ∀ z ∈ S, z.1 ∈ Ioo ε (1 - ε) →
        1 - ε / 2 ≤ |z.2 - b * z.1| := by
  have hε' : 0 < ε := by linarith
  obtain ⟨a, t, ht, htarget, _, hclear⟩ := h
  obtain ⟨hax, hay⟩ := target_endpoint_bounds hk htarget
  have htk : 1 - k ≤ t := by
    rw [abs_le] at hax
    linarith
  have ha : |a| * t ≤ 1 := by simpa [abs_mul, abs_of_pos ht] using hay
  have hat : 1 ≤ (1 + ε / 4) * t := by
    have h₁ : (1 + ε / 4) * (1 - k) ≤ (1 + ε / 4) * t :=
      mul_le_mul_of_nonneg_left htk (by positivity)
    have h₂ : k * (ε / 4) ≤ k / 8 :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    nlinarith
  refine ⟨a, (le_of_mul_le_mul_right (ha.trans hat) ht), fun b hab z hz hzu ↦ ?_⟩
  by_contra! hb
  have hzt : z.1 ∈ Icc 0 t := ⟨by linarith [hzu.1], by linarith [hzu.2]⟩
  have htri : |z.2 - a * z.1| ≤ |z.2 - b * z.1| + |a - b| * z.1 := by
    have hx : 0 ≤ z.1 := hzt.1
    calc
      _ = |(z.2 - b * z.1) - (a - b) * z.1| := by congr 1; ring
      _ ≤ |z.2 - b * z.1| + |(a - b) * z.1| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hx]
  have hgap : |a - b| * z.1 ≤ ε / 2 := by
    exact (mul_le_mul_of_nonneg_right hab hzt.1).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [hzu.2]))
  exact (not_lt_of_ge (hclear z hz z.1 hzt)) (obstacle_of_slice (by linarith))

end OrchardChecks

namespace OrchardLimit

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
open OMA.S_mo_334845 OrchardChecks OrchardFrame OrchardTiling OrchardInsertion

def core (ε : ℝ) : Set Coord := Icc ε (1 - ε) ×ˢ Icc (-3) 3

def ends (ε : ℝ) : Set Coord :=
  ((Icc (-ε) ε) ∪ (Icc (1 - ε) (1 + ε))) ×ˢ Icc (-3) 3

theorem ends_measurable (ε : ℝ) : MeasurableSet (ends ε) :=
  (measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Icc

theorem core_bounded {ε : ℝ} (hε : 0 < ε) (p : Coord) (hp : p ∈ core ε) :
    |p.1| ≤ 3 ∧ |p.2| ≤ 3 := by
  change (ε ≤ p.1 ∧ p.1 ≤ 1 - ε) ∧ (-3 ≤ p.2 ∧ p.2 ≤ 3) at hp
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

theorem strip_subset_core {ε h a : ℝ} (hε : 0 < ε) (hh : h ≤ 3 / 2) (ha : |a| ≤ 3 / 2) :
    strip ε (1 - ε) h a ⊆ core ε := by
  rintro p ⟨hp, hq⟩
  have hx : p.1 ∈ Icc ε (1 - ε) := ⟨hp.1.le,hp.2.le⟩
  have hp₀ : 0 ≤ p.1 := hε.le.trans hx.1
  have ha' : |a * p.1| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_nonneg hp₀]
    exact (mul_le_mul_of_nonneg_right ha hp₀).trans
      (mul_le_of_le_one_right (by norm_num) (by linarith [hx.2]))
  rw [abs_le] at ha'
  exact ⟨hx, ⟨by linarith [ha'.1,hq.1], by linarith [ha'.2,hq.2]⟩⟩

theorem core_into_quadrant {r s θ ε : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hε : 0 < ε)
    (hsmall : 3 * r ^ 2 / s ≤ min (ε * Real.cos θ) (ε * Real.sin θ)) :
    world r s θ '' core ε ⊆ quadrant := by
  rintro _ ⟨p, hp, rfl⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsi : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc₁ := Real.cos_le_one θ
  have hs₁ := Real.sin_le_one θ
  have hx : ε ≤ p.1 := hp.1.1
  have hy₁ : -3 ≤ p.2 := hp.2.1
  have hy₂ : p.2 ≤ 3 := hp.2.2
  have hpos (t : ℝ) (ht : 0 ≤ t) (h : 3 * r ^ 2 / s ≤ ε * t) :
      3 * r ≤ s / r * p.1 * t := by
    have h1 := (div_le_iff₀ hs).mp h
    have h2 := mul_le_mul_of_nonneg_right hx ht
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    have h4 : (3 * r) * r ≤ s * (p.1 * t) := by linarith
    have h5 := (le_div_iff₀ hr).mpr h4
    rw [show s / r * p.1 * t = s * (p.1 * t) / r by ring]
    exact h5
  have hcos := hpos (Real.cos θ) hc.le (hsmall.trans (min_le_left _ _))
  have hsin := hpos (Real.sin θ) hsi.le (hsmall.trans (min_le_right _ _))
  have hsy : p.2 * Real.sin θ ≤ 3 := by
    have h := mul_le_mul_of_nonneg_right hy₂ hsi.le
    linarith
  have hcy : -3 ≤ p.2 * Real.cos θ := by
    have h := mul_le_mul_of_nonneg_right hy₁ hc.le
    linarith
  change 0 ≤ (s/r * p.1) * Real.cos θ - (r*p.2) * Real.sin θ ∧
    0 ≤ (s/r * p.1) * Real.sin θ + (r*p.2) * Real.cos θ
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hsy hr.le],
    by nlinarith [mul_le_mul_of_nonneg_left hcy hr.le]⟩

theorem mesh_near {a A : ℝ} (hA : 0 < A) (ha : |a| ≤ A) {n : ℕ} (hn : n ≠ 0) :
    ∃ i ≤ n, |a - (-A + 2 * A * min (i : ℝ) n / n)| < 2 * A / n := by
  rw [abs_le] at ha
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let x := (a + A) * n / (2 * A)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith [ha.1]) hn'.le) (by positivity)
  have hx' : x ≤ n := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * A)).2
    nlinarith [mul_le_mul_of_nonneg_right (show a + A ≤ 2 * A by linarith [ha.2]) hn'.le]
  let i := ⌊x⌋₊
  have hi : (i : ℝ) ≤ x := Nat.floor_le hx
  have hi' : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hin : i ≤ n := by exact_mod_cast hi.trans hx'
  refine ⟨i, hin, ?_⟩
  rw [min_eq_left (Nat.cast_le.mpr hin), abs_lt]
  have he : (2 * A / (n : ℝ)) * x = a + A := by dsimp [x]; field_simp
  have h₁ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * A / n)
  have h₂ := mul_lt_mul_of_pos_left hi' (by positivity : 0 < 2 * A / n)
  rw [he] at h₁ h₂
  rw [mul_add, mul_one] at h₂
  rw [show 2*A*(i:ℝ)/n = (2*A/n)*(i:ℝ) by ring]
  constructor <;> linarith

noncomputable def gridEvent (r s θ ε h A : ℝ) (n : ℕ) : Set Orchard :=
  seen (fun i ↦ stripAvoid (normalizedObs r s θ)
    (strip ε (1 - ε) h (-A + 2 * A * min (i : ℝ) n / n))) n

noncomputable def gridProb (d s ε h A : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(d*s) * (2*h*((1-ε)-ε))) *
    (1 + (n : ℝ) * (1 - Real.exp (-(d*s) * (A*((1-ε)^2-ε^2)) / n)))

private theorem orchard_isProbability (d : ℝ≥0) : IsProbabilityMeasure (orchardLaw d) := by
  letI : ∀ _ : Grid, IsProbabilityMeasure (cellLaw d) := fun _ ↦ by
    unfold cellLaw
    infer_instance
  unfold orchardLaw
  infer_instance

theorem grid_probability (d : ℝ≥0) {r s θ ε h A : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hsmall : 3*r^2/s ≤ min (ε*Real.cos θ) (ε*Real.sin θ)) (hh : 0 < h) (hh' : h ≤ 3/2)
    (hA : 0 ≤ A) (hA' : A ≤ 3/2) (hw : (2*A)*(1-ε) < 2*h) (n : ℕ) (hn : n ≠ 0) :
    (orchardLaw d).real (gridEvent r s θ ε h A n) = gridProb d s ε h A n := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  refine mesh_probability (orchardLaw d) (normalizedObs r s θ)
    (fun _ hB ↦ normalized_void_measurable hr.ne' hs.ne' hB) (core ε) ?_
    ε (1-ε) h A hε.le (by linarith) hh hA ?_ hw n hn
  · intro B hB hsub
    exact normalized_void_area hr hs d 3 hB
      (fun p hp ↦ core_bounded hε p (hsub hp))
      ((Set.image_mono hsub).trans (core_into_quadrant hr hs hθ hε hsmall))
  · intro a ha
    exact strip_subset_core hε hh' ((abs_le.mpr ha).trans hA')

theorem lintegral_section_indicator {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (C : Set (A × B)) (hC : MeasurableSet C) (p : B) :
    (∫⁻ x, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x,p) ∂μ) = μ ((fun x ↦ (x,p)) ⁻¹' C) := by
  classical
  let f : A → A × B := fun x ↦ (x,p)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  let S := f ⁻¹' C
  have hS : MeasurableSet S := hf hC
  have he (x : A) : C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x,p) =
      S.indicator (fun _ ↦ 1) x := by
    by_cases h : (x,p) ∈ C <;> simp [S, f, h]
  exact (lintegral_congr he).trans (lintegral_indicator_one hS)

theorem inserted_prob_eq (d : ℝ≥0) (r : ℝ) (p : Plane) :
    insertedProbability d r p = orchardLaw d {ω | insertedVisible ω r p} := by
  let C : Set (Orchard × Plane) := {q | insertedVisible q.1 r q.2}
  have hC : MeasurableSet C := (isClosed_insertedVisible r).measurableSet
  exact lintegral_section_indicator (orchardLaw d) C hC p

theorem inserted_prob_real (d : ℝ≥0) (r : ℝ) (p : Plane) :
    (insertedProbability d r p).toReal = (orchardLaw d).real {ω | insertedVisible ω r p} :=
  congrArg ENNReal.toReal (inserted_prob_eq d r p)

def normalizedEvent (r s θ : ℝ) : Set Orchard :=
  {ω | normalizedVisible (r^2/s) (normalizedObs r s θ ω)}

theorem normalized_prob (d : ℝ≥0) {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s) (hk : r^2/s < 1) :
    (insertedProbability d r (vec (world r s θ (1,0)))).toReal =
      (orchardLaw d).real (normalizedEvent r s θ) := by
  rw [inserted_prob_real]
  congr 1
  ext ω
  change insertedVisible ω r _ ↔ normalizedVisible (r^2/s) (normal r s θ '' observed ω)
  rw [observed_eq]
  exact insertion_world hr hs hk ω

theorem ends_bound {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure Coord).real (ends ε) ≤ 24 * ε := by
  let A := Icc (-ε) ε ×ˢ Icc (-3 : ℝ) 3
  let B := Icc (1 - ε) (1 + ε) ×ˢ Icc (-3 : ℝ) 3
  have he : ends ε = A ∪ B := by
    ext z
    simp only [ends, A, B, mem_prod, mem_union]
    tauto
  have ha : (volume : Measure Coord).real A = 12 * ε := by
    change (volume : Measure Coord).real (Icc (-ε) ε ×ˢ Icc (-3 : ℝ) 3) = _
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hb : (volume : Measure Coord).real B = 12 * ε := by
    change (volume : Measure Coord).real (Icc (1-ε) (1+ε) ×ˢ Icc (-3 : ℝ) 3) = _
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hh := measureReal_union_le (μ := (volume : Measure Coord)) A B
  rw [← he, ha, hb] at hh
  linarith

theorem observed_quadrant (ω : Orchard) : observed ω ⊆ quadrant := by
  rintro _ ⟨i,k,_,rfl⟩
  exact ⟨add_nonneg (Nat.cast_nonneg _) ((ω i).2 k).1.property.1,
    add_nonneg (Nat.cast_nonneg _) ((ω i).2 k).2.property.1⟩

theorem prob_hit_ends (d : ℝ≥0) {r s θ ε : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hε : 0 < ε) (hε' : ε < 1/2) :
    (orchardLaw d).real (stripAvoid (normalizedObs r s θ) (ends ε))ᶜ ≤ 24 * d * s * ε := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  let B := ends ε ∩ world r s θ ⁻¹' quadrant
  have hB : MeasurableSet B := (ends_measurable ε).inter
    ((worldEquiv (θ := θ) hr.ne' hs.ne').measurable measurableSet_quadrant)
  have he : stripAvoid (normalizedObs r s θ) (ends ε) = stripAvoid (normalizedObs r s θ) B := by
    ext ω
    change Disjoint _ _ ↔ Disjoint _ _
    constructor
    · exact fun h ↦ h.mono_right inter_subset_left
    · intro h
      refine Set.disjoint_left.mpr fun b hb hb' ↦ Set.disjoint_left.mp h hb ⟨hb', ?_⟩
      obtain ⟨x,hx,rfl⟩ := hb
      change world r s θ (normal r s θ x) ∈ quadrant
      rw [world_normal hr.ne' hs.ne']
      exact observed_quadrant ω hx
  have hbound (p : Coord) (hp : p ∈ B) : |p.1| ≤ 3 ∧ |p.2| ≤ 3 := by
    rcases hp.1 with ⟨hp | hp, hq⟩ <;>
      exact ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩, abs_le.mpr hq⟩
  have hq : world r s θ '' B ⊆ quadrant := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have hv := normalized_void_area hr hs d 3 hB hbound hq
  have hfin : (volume : Measure Coord) (ends ε) ≠ ∞ := by
    have heq : ends ε ⊆ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := fun p hp ↦ by
      rcases hp with ⟨hp | hp, hq⟩ <;>
        exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hq⟩
    refine ne_of_lt ((measure_mono heq).trans_lt ?_)
    simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    finiteness
  have harea := (measureReal_mono (μ := (volume : Measure Coord)) (s₁ := B)
    (s₂ := ends ε) inter_subset_left hfin).trans (ends_bound hε.le)
  have hm : MeasurableSet (stripAvoid (normalizedObs r s θ) B) :=
    normalized_void_measurable hr.ne' hs.ne' hB
  rw [he, measureReal_compl hm, probReal_univ]
  change 1 - (orchardLaw d).real {ω | Disjoint (normalizedObs r s θ ω) B} ≤ _
  rw [hv]
  have h := Real.add_one_le_exp (-((d : ℝ) * s) * (volume : Measure Coord).real B)
  have hm := mul_le_mul_of_nonneg_left harea (show 0 ≤ (d:ℝ)*s by positivity)
  linarith

private theorem grid_slope_bounds {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    |-A + 2*A*min (i:ℝ) n / n| ≤ A := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd₁ : 0 ≤ 2*A*min (i:ℝ) n / n := by positivity
  have hd₂ : 2*A*min (i:ℝ) n / n ≤ 2*A :=
    (div_le_iff₀ hn').mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem disjoint_strip_iff {S : Set Coord} {l u h a : ℝ} :
    Disjoint S (strip l u h a) ↔ ∀ z ∈ S, z.1 ∈ Ioo l u → h ≤ |z.2 - a*z.1| := by
  rw [Set.disjoint_left]
  constructor
  · intro hh z hz hx
    apply le_of_not_gt
    intro hy
    rw [abs_lt] at hy
    exact hh hz ⟨hx, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rintro hh z hz ⟨hx,hy⟩
    have hy' : |z.2 - a*z.1| < h := by
      rw [abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (not_lt_of_ge (hh z hz hx)) hy'

theorem mesh_sandwich (d : ℝ≥0) {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (n : ℕ) (hn : 17 ≤ n) {ε : ℝ}
    (he : ε = (8 : ℝ) / (n : ℝ)) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hk : r^2/s < ε/8)
    (hsmall : 3*r^2/s ≤ min (ε*Real.cos θ) (ε*Real.sin θ)) :
    gridProb d s ε (1+ε) (1-ε) n - 24*d*s*ε ≤
        (insertedProbability d r (vec (world r s θ (1,0)))).toReal ∧
    (insertedProbability d r (vec (world r s θ (1,0)))).toReal ≤
        gridProb d s ε (1-ε/2) (1+ε/4) n := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  have hn' : 0 < n := by omega
  have hk' : 0 < r^2/s := by positivity
  have hl := grid_probability d hr hs hθ hε hε' hsmall
    (h := 1+ε) (A := 1-ε) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ε]) n (by omega)
  have hu := grid_probability d hr hs hθ hε hε' hsmall
    (h := 1-ε/2) (A := 1+ε/4) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg ε]) n (by omega)
  rw [normalized_prob d hr hs (by linarith)]
  constructor
  · have hsub : gridEvent r s θ ε (1+ε) (1-ε) n ⊆ normalizedEvent r s θ ∪
        (stripAvoid (normalizedObs r s θ) (ends ε))ᶜ := by
      rintro ω ⟨i, hi, havoid⟩
      by_cases hend : Disjoint (normalizedObs r s θ ω) (ends ε)
      · apply Or.inl
        let a := -(1-ε) + 2*(1-ε)*min (i:ℝ) n / n
        have ha : |a| < 1 :=
          (grid_slope_bounds (by linarith : 0 ≤ 1-ε) hn' i).trans_lt (by linarith)
        apply normalized_lower hk' (by linarith) hε' ha (disjoint_strip_iff.mp havoid)
        intro z hz hleft hnot
        apply le_of_not_gt
        intro habs
        rw [abs_lt] at habs
        apply Set.disjoint_left.mp hend hz
        refine ⟨?_, ⟨habs.1.le, habs.2.le⟩⟩
        by_cases hz' : z.1 ≤ ε
        · exact Or.inl ⟨hleft.1.le, hz'⟩
        · exact Or.inr ⟨le_of_not_gt (fun h ↦ hnot ⟨lt_of_not_ge hz',h⟩), hleft.2.le⟩
      · exact Or.inr hend
    have hmono := measureReal_mono (μ := orchardLaw d) hsub
      (measure_ne_top _ _)
    have hsum := measureReal_union_le (μ := orchardLaw d) (normalizedEvent r s θ)
      (stripAvoid (normalizedObs r s θ) (ends ε))ᶜ
    rw [hl] at hmono
    linarith [prob_hit_ends d (θ := θ) hr hs hε hε']
  · have hsub : normalizedEvent r s θ ⊆ gridEvent r s θ ε (1-ε/2) (1+ε/4) n := by
      intro ω hω
      obtain ⟨a, ha, hprops⟩ := normalized_upper (S := normalizedObs r s θ ω) hk' hk hε' hω
      have ha' : 0 < 1+ε/4 := by positivity
      obtain ⟨i,hi,hd⟩ := mesh_near ha' ha (Nat.ne_of_gt hn')
      refine ⟨i, hi, disjoint_strip_iff.mpr (hprops _ ?_)⟩
      have hn'' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
      have hg : 2*(1+ε/4)/(n:ℝ) ≤ ε/2 := by
        apply (div_le_iff₀ hn'').mpr
        rw [show ε / 2 * (n : ℝ) = 4 by rw [he]; field_simp; norm_num]
        linarith
      exact hd.le.trans hg
    exact (measureReal_mono (μ := orchardLaw d) hsub (measure_ne_top _ _)).trans_eq hu

noncomputable def front (θ : ℝ) : Set Coord :=
  Ioo (1/8) (1/4) ×ˢ (if Real.sin θ ≤ Real.cos θ then Ioo 0 (1/8) else Ioo (-(1/8)) 0)

theorem front_bounds {θ : ℝ} {p : Coord} (hp : p ∈ front θ) :
    p.1 ∈ Ioo (1/8) (1/4) ∧ |p.2| ≤ 1/8 := by
  refine ⟨hp.1, ?_⟩
  have hy := hp.2
  unfold front at hp
  change p.2 ∈ (if Real.sin θ ≤ Real.cos θ then Ioo 0 (1/8) else Ioo (-(1/8)) 0) at hy
  rw [abs_le]
  split_ifs at hy <;> exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem front_measurable (θ : ℝ) : MeasurableSet (front θ) := by
  unfold front
  split_ifs <;> exact measurableSet_Ioo.prod measurableSet_Ioo

theorem front_area (θ : ℝ) : (volume : Measure Coord).real (front θ) = 1/64 := by
  unfold front
  split_ifs <;> rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] <;> norm_num

theorem front_quad {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hk : r^2/s ≤ 1/4) :
    world r s θ '' front θ ⊆ quadrant := by
  rintro _ ⟨p,hp,rfl⟩
  have hc : 0 ≤ Real.cos θ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  have hsi : 0 ≤ Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le
  have hp' := front_bounds hp
  have hk' : r ≤ s/r := by
    have h := (div_le_iff₀ hs).mp hk
    apply (le_div_iff₀ hr).2
    nlinarith
  have hx : r/8 ≤ s/r*p.1 := by
    have h₁ := mul_le_mul_of_nonneg_right hk' (by norm_num : 0 ≤ (1/8:ℝ))
    have h₂ := mul_le_mul_of_nonneg_left hp'.1.1.le (div_nonneg hs.le hr.le)
    linarith
  have hy := hp.2
  change p.2 ∈ (if Real.sin θ ≤ Real.cos θ then Ioo 0 (1/8) else Ioo (-(1/8)) 0) at hy
  change 0 ≤ (s/r*p.1) * Real.cos θ - r*p.2*Real.sin θ ∧
    0 ≤ (s/r*p.1) * Real.sin θ + r*p.2*Real.cos θ
  rw [abs_le] at hp'
  have ht : 0 ≤ s/r*p.1 := by linarith
  split_ifs at hy with ht'
  · have h₁ := mul_le_mul_of_nonneg_left hp'.2.2 hr.le
    have h₂ := mul_le_mul_of_nonneg_right (show r*p.2 ≤ s/r*p.1 by linarith) hsi
    have h₃ := mul_le_mul_of_nonneg_left ht' ht
    exact ⟨by linarith, add_nonneg (mul_nonneg ht hsi)
      (mul_nonneg (mul_nonneg hr.le hy.1.le) hc)⟩
  · have h₁ : -(s/r*p.1) ≤ r*p.2 := by
      have hh := mul_le_mul_of_nonneg_left hp'.2.1 hr.le
      linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ hc
    have h₃ := mul_le_mul_of_nonneg_left (le_of_not_ge ht') ht
    exact ⟨sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr.le hy.2.le) hsi).trans (mul_nonneg ht hc)), by linarith⟩

theorem normalized_front_clear {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1/4)
    {S : Set Coord} (h : normalizedVisible k S) (θ : ℝ) : Disjoint S (front θ) := by
  obtain ⟨a,t,ht,hEq,_,hclear⟩ := h
  have ⟨htb, hat⟩ := target_endpoint_bounds hk hEq
  have ht' : 3/4 ≤ t := by rw [abs_le] at htb; linarith [htb.2]
  have ha : |a| ≤ 4/3 := by
    have h₁ := mul_le_mul_of_nonneg_left ht' (abs_nonneg a)
    rw [abs_mul, abs_of_pos ht] at hat
    linarith
  refine Set.disjoint_left.mpr fun p hp hf ↦ ?_
  obtain ⟨hx, hy⟩ := front_bounds hf
  have hpx : 0 ≤ p.1 := by linarith [hx.1]
  have hseg : p.1 ∈ Icc 0 t := ⟨hpx, by linarith [hx.2]⟩
  have h₁ : |a*p.1| ≤ (4/3)*(1/4) := by
    rw [abs_mul, abs_of_nonneg hpx]
    exact mul_le_mul ha hx.2.le hpx (by norm_num)
  have h₂ : |p.2-a*p.1| < 1 := by
    linarith [abs_sub p.2 (a*p.1)]
  exact (not_lt_of_ge (hclear p hp p.1 hseg)) (obstacle_of_slice h₂)

theorem probability_decay (d : ℝ≥0) {r s θ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hk : r^2/s ≤ 1/4) :
    (insertedProbability d r (vec (world r s θ (1,0)))).toReal ≤ Real.exp (-(d*s)/64) := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  have hk' : 0 < r^2/s := by positivity
  rw [normalized_prob d hr hs (by linarith)]
  have hsub : normalizedEvent r s θ ⊆ {ω | Disjoint (normalizedObs r s θ ω) (front θ)} :=
    fun _ h ↦ normalized_front_clear hk' hk h θ
  refine (measureReal_mono (μ := orchardLaw d) hsub (measure_ne_top _ _)).trans_eq ?_
  rw [normalized_void_area hr hs d 1 (front_measurable θ) ?_ (front_quad hr hs hθ hk), front_area]
  congr 1
  ring
  intro p hp
  obtain ⟨hx, hy⟩ := front_bounds hp
  rw [abs_le]
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith⟩

end OrchardLimit


open MeasureTheory Set Filter
open scoped ENNReal

namespace OrchardPolar

abbrev Coord := ℝ × ℝ

def positiveQuadrant : Set Coord := Ioi 0 ×ˢ Ioi 0

def closedQuadrant : Set Coord := Ici 0 ×ˢ Ici 0

def polarWedge : Set Coord := Ioi 0 ×ˢ Ioo 0 (Real.pi / 2)

theorem quadrant_ae_eq : closedQuadrant =ᵐ[(volume : Measure Coord)] positiveQuadrant := by
  have h (S : Set Coord) (hs : (volume : Measure Coord) S = 0) :
      ∀ᵐ z ∂(volume : Measure Coord), z ∉ S := by
    rw [ae_iff]
    simpa using hs
  have h₁ : ∀ᵐ z : Coord ∂volume, z.1 ≠ 0 := by
    have hh : (volume : Measure Coord) ({0} ×ˢ univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    simpa using h _ hh
  have h₂ : ∀ᵐ z : Coord ∂volume, z.2 ≠ 0 := by
    have hh : (volume : Measure Coord) (univ ×ˢ {0}) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    simpa using h _ hh
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  apply propext
  change (0 ≤ z.1 ∧ 0 ≤ z.2) ↔ (0 < z.1 ∧ 0 < z.2)
  exact and_congr ⟨fun h ↦ lt_of_le_of_ne h hz₁.symm, le_of_lt⟩
    ⟨fun h ↦ lt_of_le_of_ne h hz₂.symm, le_of_lt⟩

theorem polarWedge_subset : polarWedge ⊆ polarCoord.target := by
  rw [polarCoord_target]
  rintro z ⟨hz₁, hz₂⟩
  exact ⟨hz₁, ⟨by linarith [hz₂.1, Real.pi_pos], by linarith [hz₂.2, Real.pi_pos]⟩⟩

theorem polarWedge_iff {z : Coord} (hz : z ∈ polarCoord.target) :
    polarCoord.symm z ∈ positiveQuadrant ↔ z ∈ polarWedge := by
  rw [polarCoord_target] at hz
  change (0 < z.1 * Real.cos z.2 ∧ 0 < z.1 * Real.sin z.2) ↔
    0 < z.1 ∧ (0 < z.2 ∧ z.2 < Real.pi / 2)
  have hrad : 0 < z.1 := hz.1
  constructor
  · rintro ⟨hcos, hsin⟩
    have hc : 0 < Real.cos z.2 := pos_of_mul_pos_right hcos hrad.le
    have hs : 0 < Real.sin z.2 := pos_of_mul_pos_right hsin hrad.le
    refine ⟨hrad, ?_, ?_⟩
    · by_contra! hn
      rcases hn.lt_or_eq with hn' | hn'
      · exact (not_lt_of_gt hs) (Real.sin_neg_of_neg_of_neg_pi_lt hn' hz.2.1)
      · simp [hn'] at hs
    · by_contra! hn
      exact (not_lt_of_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith [hz.2.2, Real.pi_pos]))) hc
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨mul_pos h (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₂⟩),
      mul_pos h (Real.sin_pos_of_pos_of_lt_pi h₁ (by linarith [Real.pi_pos]))⟩

theorem quadrant_lintegral (g : Coord → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in closedQuadrant, g x) =
      ∫⁻ θ in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioi 0,
        ENNReal.ofReal s * g (s * Real.cos θ, s * Real.sin θ) := by
  rw [Measure.restrict_congr_set quadrant_ae_eq]
  have hp := lintegral_comp_polarCoord_symm (positiveQuadrant.indicator g)
  have hP : MeasurableSet positiveQuadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have hW : MeasurableSet polarWedge := measurableSet_Ioi.prod measurableSet_Ioo
  rw [lintegral_indicator hP] at hp
  have he (z : Coord) (hz : z ∈ polarCoord.target) :
      ENNReal.ofReal z.1 • positiveQuadrant.indicator g (polarCoord.symm z) =
      polarWedge.indicator (fun x ↦ ENNReal.ofReal x.1 *
        g (x.1 * Real.cos x.2, x.1 * Real.sin x.2)) z := by
    by_cases hw : z ∈ polarWedge
    · rw [indicator_of_mem hw, indicator_of_mem ((polarWedge_iff hz).mpr hw), smul_eq_mul]
      rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h ↦ hw ((polarWedge_iff hz).mp h)), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet he,
    setLIntegral_indicator hW, inter_eq_self_of_subset_left polarWedge_subset] at hp
  rw [← hp, polarWedge, Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply lintegral_prod_symm
  exact (Measurable.ennreal_ofReal measurable_fst |>.mul (hg.comp (by fun_prop))).aemeasurable

theorem scaled_radial_lintegral (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ 2) * ∫⁻ s in Ioi 0, ENNReal.ofReal s * g s =
      ∫⁻ s in Ioi 0, ENNReal.ofReal s * g (s / r) := by
  let h : ℝ → ℝ≥0∞ := (Ioi 0).indicator (fun s ↦ ENNReal.ofReal s * g (s / r))
  have hmap : (∫⁻ s, h (r * s)) = ENNReal.ofReal r⁻¹ * ∫⁻ y, h y := by
    have h1 : ∫⁻ y, h y ∂Measure.map (r * ·) volume = ∫⁻ s, h (r * s) :=
      lintegral_map_equiv h (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv
    rw [← h1, Real.map_volume_mul_left hr.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hr)]
    rfl
  have he (s : ℝ) :
      h (r * s) = ENNReal.ofReal r * (Ioi 0).indicator (fun y ↦ ENNReal.ofReal y * g y) s := by
    by_cases hs : 0 < s
    · dsimp [h]
      rw [indicator_of_mem (show r * s ∈ Ioi (0 : ℝ) from mul_pos hr hs),
        indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), ENNReal.ofReal_mul hr.le,
        mul_div_cancel_left₀ _ hr.ne', mul_assoc]
    · dsimp [h]
      rw [indicator_of_notMem (show r * s ∉ Ioi (0 : ℝ) from
        not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hs))),
        indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), mul_zero]
  simp_rw [he] at hmap
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioi] at hmap
  have hmul := congrArg (ENNReal.ofReal r * ·) hmap
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← pow_two, ← mul_assoc,
    ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul,
    show h = _ from rfl, lintegral_indicator measurableSet_Ioi] at hmul
  exact hmul

end OrchardPolar


open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_334845

namespace OrchardChecks

private theorem moment_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-b * x)) (Ioi 0) := by
  have hn : -1 < (n : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := b) hn one_pos hb)

private theorem moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ in Ioi 0, x ^ n * Real.exp (-b * x)) =
      (n.factorial : ℝ) / b ^ (n + 1) := by
  have hn : -1 < (n : ℝ) := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg _)
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) (b := b) one_pos hn hb
  rw [div_one, one_div_one, mul_one, div_one, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg hb.le, ← Nat.cast_add_one, Real.rpow_natCast] at h
  simpa only [Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv, mul_comm] using h

theorem radial_constant {d : ℝ} (hd : 0 < d) :
    d * (Real.pi / 2) * (∫ s : ℝ in Ioi 0, s * (1 + d * s) * Real.exp (-2 * d * s)) =
      Real.pi / (4 * d) := by
  have hb : 0 < 2 * d := by positivity
  have he (s : ℝ) : s * (1 + d * s) * Real.exp (-2 * d * s) =
      (s ^ 1 * Real.exp (-(2 * d) * s)) + d * (s ^ 2 * Real.exp (-(2 * d) * s)) := by
    rw [show (-2 : ℝ) * d = -(2 * d) by ring]
    ring
  simp_rw [he]
  rw [integral_add (moment_integrable 1 hb) ((moment_integrable 2 hb).const_mul d),
    integral_const_mul, moment 1 hb, moment 2 hb]
  norm_num [Nat.factorial]
  field_simp
  ring

noncomputable def angleRadiusMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioo 0 (Real.pi / 2))).prod
    ((volume : Measure ℝ).restrict (Ioi 0))

theorem orchard_limit_of_radial {d : ℝ≥0} (hd : 0 < d)
    (p : ℝ → ℝ × ℝ → ℝ) {K c : ℝ} (hc : 0 < c)
    (hrep : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
        ENNReal.ofReal ((d : ℝ) * ∫ z, z.2 * p r z ∂angleRadiusMeasure))
    (hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun z ↦ z.2 * p r z) angleRadiusMeasure)
    (hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂angleRadiusMeasure,
      ‖z.2 * p r z‖ ≤ K * (z.2 * Real.exp (-c * z.2)))
    (hlim : ∀ᵐ z ∂angleRadiusMeasure, Tendsto (fun r ↦ p r z) (𝓝[>] 0)
      (𝓝 ((1 + (d : ℝ) * z.2) * Real.exp (-2 * (d : ℝ) * z.2)))) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) *
        ∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi / (4 * d)))) := by
  let g : ℝ → ℝ := fun s ↦ s * (1 + (d : ℝ) * s) * Real.exp (-2 * (d : ℝ) * s)
  have hl : ∀ᵐ z ∂angleRadiusMeasure, Tendsto (fun r ↦ z.2 * p r z) (𝓝[>] 0) (𝓝 (g z.2)) :=
    hlim.mono fun z hz ↦ by simpa only [g, mul_assoc] using tendsto_const_nhds.mul hz
  have hfi : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 (Real.pi / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun z : ℝ × ℝ ↦ K * (z.2 * Real.exp (-c * z.2))) angleRadiusMeasure := by
    have hmoment := moment_integrable 1 hc
    simp only [pow_one] at hmoment
    exact (integrable_const K).mul_prod hmoment
  have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hi hl
  have hn : 0 < (d : ℝ) := by exact_mod_cast hd
  have htarget : (d : ℝ) * ∫ z, g z.2 ∂angleRadiusMeasure = Real.pi / (4 * (d : ℝ)) := by
    unfold angleRadiusMeasure
    rw [show (fun z : ℝ × ℝ ↦ g z.2) = (fun z : ℝ × ℝ ↦ (1 : ℝ) * g z.2) by ext; simp,
      integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) g, integral_const, measureReal_def,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 2), smul_eq_mul, mul_one,
      ← mul_assoc]
    exact radial_constant hn
  have ht : Tendsto (fun r ↦ (d : ℝ) * ∫ z, z.2 * p r z ∂angleRadiusMeasure) (𝓝[>] 0)
      (𝓝 ((d : ℝ) * ∫ z, g z.2 ∂angleRadiusMeasure)) := tendsto_const_nhds.mul h
  have h' : Tendsto (fun r ↦ ENNReal.ofReal ((d : ℝ) * ∫ z, z.2 * p r z ∂angleRadiusMeasure))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((d : ℝ) * ∫ z, g z.2 ∂angleRadiusMeasure))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [htarget] at h'
  exact h'.congr' (hrep.mono fun r hr ↦ hr.symm)

end OrchardChecks

namespace OrchardLimit

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open OMA.S_mo_334845 OrchardChecks OrchardFrame OrchardTiling OrchardInsertion
open OrchardPolar hiding Coord

noncomputable def epsilon (n : ℕ) : ℝ := (8 : ℝ) / (n : ℝ)

theorem epsilon_limit : Tendsto epsilon atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [show epsilon = (fun n : ℕ ↦ (8 : ℝ) * (n : ℝ)⁻¹) by
    funext n; exact div_eq_mul_inv _ _]
  simpa only [mul_zero] using (tendsto_const_nhds (x := (8 : ℝ))).mul h

private theorem exp_quot_limit {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-(x n) / n))) atTop (𝓝 a) := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hf : HasDerivAt f 1 0 := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(0:ℝ))).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    simpa only [f, zero_sub, neg_neg] using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub he
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnx : Tendsto (fun n : ℕ ↦ x n / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hx.mul hn
  have hpos : ∀ᶠ n in atTop, 0 < x n := (tendsto_order.mp hx).1 0 ha
  have hnp : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hnz : Tendsto (fun n : ℕ ↦ x n / n) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hnx, ?_⟩
    filter_upwards [hpos, hnp] with n hn hn' using
      (div_pos hn (Nat.cast_pos.mpr hn')).ne'
  have h := hx.mul (hf.tendsto_slope.comp hnz)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hpos, hnp] with n hn hn'
  change x n * slope f 0 (x n / n) = _
  rw [slope_def_field]
  simp only [f, neg_zero, Real.exp_zero, sub_self, sub_zero, neg_div]
  have hx₀ := hn.ne'
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  field_simp

theorem grid_limit {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    {h A : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 1)) (hA : Tendsto A atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ gridProb d s (epsilon n) (h n) (A n) n) atTop
      (𝓝 ((1+d*s)*Real.exp (-2*d*s))) := by
  have hu : Tendsto (fun n ↦ 1 - epsilon n) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub epsilon_limit
  have hspan := hu.sub epsilon_limit
  have hshape := (hu.pow 2).sub (epsilon_limit.pow 2)
  have hq : Tendsto (fun n ↦ (d*s)*(A n*((1-epsilon n)^2-epsilon n^2))) atTop (𝓝 (d*s)) := by
    simpa using (tendsto_const_nhds (x := d*s)).mul (hA.mul hshape)
  have ht := exp_quot_limit (mul_pos hd hs) hq
  have he : Tendsto (fun n ↦ -(d*s)*(2*h n*((1-epsilon n)-epsilon n))) atTop (𝓝 (-2*d*s)) := by
    convert (tendsto_const_nhds (x := -(d*s))).mul
      (((tendsto_const_nhds (x := (2:ℝ))).mul hh).mul hspan) using 1 <;> norm_num <;> ring
  have hp := (Real.continuous_exp.continuousAt.tendsto.comp he).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add ht)
  simpa [gridProb, Function.comp_def, mul_comm] using hp

noncomputable def probability (d : ℝ≥0) (r : ℝ) (z : Coord) : ℝ :=
  (insertedProbability d r (vec (world r z.2 z.1 (1,0)))).toReal

theorem pointwise_limit (d : ℝ≥0) (hd : 0 < d) {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Tendsto (fun r ↦ probability d r (θ,s)) (𝓝[>] (0:ℝ))
      (𝓝 ((1+d*s)*Real.exp (-2*d*s))) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : Tendsto (fun n ↦ 1+epsilon n) atTop (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add epsilon_limit
  have hA : Tendsto (fun n ↦ 1-epsilon n) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub epsilon_limit
  have hh' : Tendsto (fun n ↦ 1-epsilon n/2) atTop (𝓝 (1:ℝ)) := by
    simpa only [zero_div, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (epsilon_limit.div_const 2)
  have hA' : Tendsto (fun n ↦ 1+epsilon n/4) atTop (𝓝 (1:ℝ)) := by
    simpa only [zero_div, add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
      (epsilon_limit.div_const 4)
  have hlo := (grid_limit hd' hs he hA).sub ((tendsto_const_nhds (x := 24*(d:ℝ)*s)).mul epsilon_limit)
  rw [mul_zero, sub_zero] at hlo
  have hhi := grid_limit hd' hs hh' hA'
  have hbounds (n : ℕ) (hn : 17 ≤ n) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), gridProb d s (epsilon n) (1+epsilon n) (1-epsilon n) n
          - 24*d*s*epsilon n ≤ probability d r (θ,s) ∧
        probability d r (θ,s) ≤ gridProb d s (epsilon n) (1-epsilon n/2) (1+epsilon n/4) n := by
    have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
    have he₁ : 0 < epsilon n := by unfold epsilon; positivity
    have he₂ : epsilon n < 1/2 := by unfold epsilon; apply (div_lt_iff₀ (by positivity)).2; linarith
    have ht₁ : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have ht₂ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsmall : Tendsto (fun r : ℝ ↦ r^2/s) (𝓝[>] 0) (𝓝 0) := by
      have hm : Continuous (fun r : ℝ ↦ r^2/s) := by fun_prop
      have ht : ContinuousWithinAt _ (Ioi (0:ℝ)) (0:ℝ) := hm.continuousAt.continuousWithinAt
      simpa [ContinuousWithinAt] using ht
    have hquad : Tendsto (fun r : ℝ ↦ 3*r^2/s) (𝓝[>] 0) (𝓝 0) := by
      have hm : Continuous (fun r : ℝ ↦ 3*r^2/s) := by fun_prop
      have ht : ContinuousWithinAt _ (Ioi (0:ℝ)) (0:ℝ) := hm.continuousAt.continuousWithinAt
      simpa [ContinuousWithinAt] using ht
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hsmall).2 (epsilon n / 8) (by positivity),
      (tendsto_order.mp hquad).2 _ (lt_min (by positivity : 0 < epsilon n*Real.cos θ)
        (by positivity : 0 < epsilon n*Real.sin θ))] with r hr hk hq
    exact mesh_sandwich d hr hs hθ n hn rfl he₁ he₂ hk hq.le
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n, hn, hna⟩ := ((eventually_ge_atTop 17).and ((tendsto_order.mp hlo).1 a ha)).exists
    exact (hbounds n hn).mono fun _ h ↦ hna.trans_le h.1
  · intro a ha
    obtain ⟨n, hn, hna⟩ := ((eventually_ge_atTop 17).and ((tendsto_order.mp hhi).2 a ha)).exists
    exact (hbounds n hn).mono fun _ h ↦ h.2.trans_lt hna

theorem measurable_vec : Measurable (vec : Coord → Plane) := by
  have h : Continuous (OrchardFrame.vec : Coord → Plane) := by
    unfold OrchardFrame.vec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  exact h.measurable

theorem measurable_world_center (r : ℝ) : Measurable (fun z : Coord ↦ vec (world r z.2 z.1 (1,0))) := by
  apply measurable_vec.comp
  simp_rw [world_at_center]
  fun_prop

theorem probability_measurable (d : ℝ≥0) (r : ℝ) : Measurable (probability d r) :=
  ((insertedProbability_measurable d r).comp (measurable_world_center r)).ennreal_toReal

theorem probability_NN (d : ℝ≥0) (r : ℝ) (p : Plane) :
    insertedProbability d r p ≠ ∞ := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  rw [inserted_prob_eq]
  exact measure_ne_top _ _

theorem probability_bounds (d : ℝ≥0) (r : ℝ) (z : Coord) :
    0 ≤ probability d r z ∧ probability d r z ≤ 1 := by
  have : IsProbabilityMeasure (orchardLaw d) := orchard_isProbability d
  unfold probability
  rw [inserted_prob_real]
  constructor
  · exact measureReal_nonneg
  · have hh := measure_mono (μ := orchardLaw d)
      (subset_univ {ω : Orchard | insertedVisible ω r (vec (world r z.2 z.1 (1,0)))})
    rw [measure_univ] at hh
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hh

theorem scaled_expectation (d : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (z.2 * probability d r z) ∂angleRadiusMeasure := by
  let g : Coord → ℝ≥0∞ := fun p ↦ insertedProbability d r (vec p)
  have hg : Measurable g := (insertedProbability_measurable d r).comp measurable_vec
  have htile (i : Grid) :
      (∫⁻ a : OrchardTiling.Mark, insertedProbability d r (position i a)) =
      ∫⁻ p, g p ∂(volume : Measure Coord).restrict (tile i) :=
    (measurePreserving_cellOffset i).lintegral_comp hg
  rw [count_expectation]
  simp_rw [htile]
  rw [← lintegral_sum_measure, tiled_volume]
  change ENNReal.ofReal (r^2) * ((d : ℝ≥0∞) * ∫⁻ p in closedQuadrant, g p) = _
  rw [quadrant_lintegral g hg, mul_left_comm]
  congr 1
  have him : Measurable (fun θ : ℝ ↦ ∫⁻ s in Ioi 0,
      ENNReal.ofReal s * g (s * Real.cos θ, s * Real.sin θ)) :=
    Measurable.lintegral_prod_right (f := fun θ s ↦ ENNReal.ofReal s *
      g (s * Real.cos θ, s * Real.sin θ)) ((measurable_snd.ennreal_ofReal).mul (hg.comp (by fun_prop)))
  rw [← lintegral_const_mul _ him]
  unfold angleRadiusMeasure
  have hM : Measurable (fun z : Coord ↦ ENNReal.ofReal (z.2 * probability d r z)) :=
    (measurable_snd.mul (probability_measurable d r)).ennreal_ofReal
  rw [lintegral_prod _ hM.aemeasurable]
  apply lintegral_congr
  intro θ
  rw [scaled_radial_lintegral (fun s ↦ g (s * Real.cos θ, s * Real.sin θ)) hr]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 ≤ s := (show 0 < s from hs).le
  have hP := probability_NN d r (vec (world r s θ (1,0)))
  unfold probability
  change ENNReal.ofReal s * g (s/r * Real.cos θ, s/r * Real.sin θ) =
    ENNReal.ofReal (s * (insertedProbability d r (vec (world r s θ (1,0)))).toReal)
  rw [ENNReal.ofReal_mul hs', ENNReal.ofReal_toReal hP]
  simp only [g, world_at_center]

theorem ae_angle_radius :
    ∀ᵐ z ∂angleRadiusMeasure, z.1 ∈ Ioo 0 (Real.pi / 2) ∧ 0 < z.2 := by
  unfold angleRadiusMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

theorem probability_domination (d : ℝ≥0) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᵐ z ∂angleRadiusMeasure, ‖z.2 * probability d r z‖ ≤
      Real.exp ((d:ℝ)/16) * (z.2 * Real.exp (-((d:ℝ)/64) * z.2)) := by
  filter_upwards [ae_angle_radius] with z hz
  have hn := probability_bounds d r z
  have hs := hz.2
  have hd : 0 ≤ (d:ℝ) := d.coe_nonneg
  rw [Real.norm_of_nonneg (mul_nonneg hs.le hn.1)]
  have hP : probability d r z ≤ Real.exp ((d:ℝ)/16) * Real.exp (-((d:ℝ)/64) * z.2) := by
    rw [← Real.exp_add]
    by_cases hk : r^2/z.2 ≤ 1/4
    · refine (probability_decay d hr hs hz.1 hk).trans (Real.exp_le_exp.mpr ?_)
      linarith
    · have hs' : z.2 < 4 := by
        have h := (lt_div_iff₀ hs).mp (lt_of_not_ge hk)
        nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (add_nonneg hr.le zero_le_one)]
      exact hn.2.trans (by rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith)
  calc
    _ ≤ z.2 * (Real.exp ((d:ℝ)/16) * Real.exp (-((d:ℝ)/64) * z.2)) :=
      mul_le_mul_of_nonneg_left hP hs.le
    _ = _ := by ring

theorem visibility_limit (d : ℝ≥0) (hd : 0 < d) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) *
        ∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi / (4 * d)))) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : 0 < (d:ℝ)/64 := by positivity
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).and
      (((tendsto_order.mp (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0))).2 1 zero_lt_one).filter_mono
        nhdsWithin_le_nhds)
  have hmeas (r : ℝ) : Measurable (fun z ↦ z.2 * probability d r z) :=
    measurable_snd.mul (probability_measurable d r)
  have hdom (r : ℝ) (hr : 0 < r) (hr' : r < 1) :=
    probability_domination d hr hr'
  have hfi : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 (Real.pi / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun z : Coord ↦ Real.exp ((d:ℝ)/16) * (z.2 * Real.exp (-((d:ℝ)/64) * z.2)))
      angleRadiusMeasure := by
    have hmoment := moment_integrable 1 hc
    simp only [pow_one] at hmoment
    have hK : Integrable (fun _ : ℝ ↦ Real.exp ((d:ℝ)/16))
        ((volume : Measure ℝ).restrict (Ioo 0 (Real.pi / 2))) := integrable_const _
    exact hK.mul_prod hmoment
  apply orchard_limit_of_radial hd (probability d) (K := Real.exp ((d:ℝ)/16)) hc
  · filter_upwards [he] with r hr
    have hint := hi.mono' (hmeas r).aestronglyMeasurable (hdom r hr.1 hr.2)
    have hnn : ∀ᵐ z ∂angleRadiusMeasure, 0 ≤ z.2 * probability d r z :=
      ae_angle_radius.mono fun z hz ↦ mul_nonneg hz.2.le (probability_bounds d r z).1
    rw [scaled_expectation d hr.1, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.ofReal_mul d.coe_nonneg]
    simp
  · exact Eventually.of_forall fun r ↦ (hmeas r).aestronglyMeasurable
  · exact he.mono fun r hr ↦ hdom r hr.1 hr.2
  · exact ae_angle_radius.mono fun z hz ↦ pointwise_limit d hd hz.2 hz.1

end OrchardLimit

theorem OMA.solution : type_of% @OMA.S_mo_334845.main := by
  exact OrchardLimit.visibility_limit
