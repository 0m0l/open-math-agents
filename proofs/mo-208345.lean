import OMAStatements.S_mo_208345
/- References:
Bruno Brogni Uggioni, Convolution of measures - entropy growth (2015), https://mathoverflow.net/questions/208345
Yury Polyanskiy and Yihong Wu, Information Theory: From Coding to Learning (2025), Ch. 6, https://www.cambridge.org/highereducation/books/information-theory/CFF2F02ED54398148B7D8AA26E55B2BC
-/

-- Problem: Convolution of measures - entropy growth
-- Upstream: formal-conjectures statements/mo-208345.lean:0 (declaration OMA.S_mo_208345.main)

namespace Mo208345
open MeasureTheory Set Filter OMA.S_mo_208345
open scoped Topology

/- The conditional entropy contribution of a two-point mass. -/

noncomputable def pairEntropy (a b : ℝ) : ℝ :=
  Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b)

theorem pairEntropy_comm (a b : ℝ) : pairEntropy a b = pairEntropy b a := by
  simp only [pairEntropy, add_comm]

theorem pairEntropy_scale (t a b : ℝ) :
    pairEntropy (t * a) (t * b) = t * pairEntropy a b := by
  simp only [pairEntropy, ← mul_add, Real.negMulLog_mul]
  ring

theorem ratio_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ha (add_nonneg ha hb), div_le_one_of_le₀ (le_add_of_nonneg_right hb)
    (add_nonneg ha hb)⟩

theorem pairEntropy_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairEntropy a b = (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases ht : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', pairEntropy]
  have hsub : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have hscale := pairEntropy_scale (a + b) (a / (a + b)) (b / (a + b))
  rw [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht, pairEntropy] at hscale
  have hs : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self ht]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub]
  rw [pairEntropy, hs] at hscale
  simpa [pairEntropy] using hscale

theorem pairEntropy_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pairEntropy a b := by
  rw [pairEntropy_eq ha hb]
  exact mul_nonneg (add_nonneg ha hb) (Real.binEntropy_nonneg (ratio_mem ha hb).1 (ratio_mem ha hb).2)

theorem pairEntropy_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairEntropy a b ≤ (a + b) * Real.log 2 := by
  rw [pairEntropy_eq ha hb]
  exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (add_nonneg ha hb)

theorem pairEntropy_eq_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : pairEntropy a b = (a + b) * Real.log 2) : a = b := by
  by_cases ht : a + b = 0
  · linarith
  rw [pairEntropy_eq ha hb, mul_right_inj' ht, Real.binEntropy_eq_log_two] at h
  have := (div_eq_iff ht).mp h
  linarith

theorem pairEntropy_diag (a : ℝ) : pairEntropy a a = (2 * a) * Real.log 2 := by
  have h := pairEntropy_scale (2 * a) (2⁻¹) (2⁻¹)
  have he : (2 * a) * 2⁻¹ = a := by ring
  have hhalf : pairEntropy (2⁻¹ : ℝ) 2⁻¹ = Real.log 2 := by
    rw [pairEntropy_eq (by norm_num) (by norm_num)]
    rw [show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, div_one, one_mul, Real.binEntropy_two_inv]
  rwa [he, hhalf] at h

theorem sum_pairEntropy_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, pairEntropy (a i) (b i) ≤ pairEntropy (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  let m i := a i + b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  have hm i (hi : i ∈ s) : 0 ≤ m i := add_nonneg (ha i hi) (hb i hi)
  by_cases ht : A + B = 0
  · have hA' : A = 0 := by linarith
    have hB' : B = 0 := by linarith
    change _ ≤ pairEntropy A B
    rw [hA', hB']
    have ha' i (hi : i ∈ s) : a i = 0 :=
      le_antisymm (hA' ▸ Finset.single_le_sum ha hi) (ha i hi)
    have hb' i (hi : i ∈ s) : b i = 0 :=
      le_antisymm (hB' ▸ Finset.single_le_sum hb hi) (hb i hi)
    rw [Finset.sum_congr rfl (fun i hi => show pairEntropy (a i) (b i) = 0 by
      simp [ha' i hi, hb' i hi, pairEntropy])]
    simp [pairEntropy]
  have ht' : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm ht)
  have hsum : ∑ i ∈ s, m i / (A + B) = 1 := by
    rw [← Finset.sum_div]
    change (∑ i ∈ s, (a i + b i)) / (A + B) = 1
    rw [Finset.sum_add_distrib, div_self ht]
  have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (w := fun i => m i / (A + B)) (p := fun i => a i / m i)
    (fun i hi => div_nonneg (hm i hi) ht'.le) hsum
    (fun i hi => ratio_mem (ha i hi) (hb i hi))
  simp only [smul_eq_mul] at hJ
  have harg : ∑ i ∈ s, m i / (A + B) * (a i / m i) = A / (A + B) := by
    rw [show A / (A + B) = ∑ i ∈ s, a i / (A + B) from Finset.sum_div s a (A + B)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hmi : m i = 0
    · have hai : a i = 0 := by dsimp [m] at hmi; linarith [ha i hi, hb i hi]
      simp [hmi, hai]
    · field_simp
  rw [harg] at hJ
  have hlhs : (A + B) * (∑ i ∈ s, m i / (A + B) * Real.binEntropy (a i / m i)) =
      ∑ i ∈ s, pairEntropy (a i) (b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pairEntropy_eq (ha i hi) (hb i hi)]
    change (A + B) * (m i / (A + B) * Real.binEntropy (a i / m i)) =
      m i * Real.binEntropy (a i / m i)
    rw [← mul_assoc, mul_div_cancel₀ _ ht]
  have hJ' := mul_le_mul_of_nonneg_left hJ ht'.le
  rwa [hlhs, ← pairEntropy_eq hA hB] at hJ'

theorem pairEntropy_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pairEntropy a b + pairEntropy c d ≤ pairEntropy (a + c) (b + d) := by
  simpa [Fintype.sum_bool] using
    (sum_pairEntropy_le Finset.univ (fun i : Bool => if i then a else c)
      (fun i : Bool => if i then b else d)
      (fun i _ => by cases i <;> simpa)
      (fun i _ => by cases i <;> simpa))

theorem xor_pairEntropy_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (c + d) * pairEntropy a b +
        2 * min c d * ((a + b) * Real.log 2 - pairEntropy a b) ≤
      pairEntropy (a * c + b * d) (a * d + b * c) := by
  wlog hcd : c ≤ d generalizing c d
  · have h := this hd hc (le_of_not_ge hcd)
    simpa only [min_comm d c, add_comm d c,
      pairEntropy_comm (a * d + b * c) (a * c + b * d)] using h
  have hs : 0 ≤ c * (a + b) := mul_nonneg hc (add_nonneg ha hb)
  have hx := pairEntropy_add_le hs hs (mul_nonneg (sub_nonneg.mpr hcd) hb)
    (mul_nonneg (sub_nonneg.mpr hcd) ha)
  rw [pairEntropy_diag, pairEntropy_scale, pairEntropy_comm b a] at hx
  rw [show c * (a + b) + (d - c) * b = a * c + b * d by ring,
      show c * (a + b) + (d - c) * a = a * d + b * c by ring] at hx
  rw [min_eq_left hcd]
  convert hx using 1; ring

theorem pairEntropy_le_error (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      pairEntropy a b ≤ e * (a + b) + K * min a b := by
  have hcont : ContinuousAt Real.binEntropy (0 : ℝ) := Real.binEntropy_continuous.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont e he
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / δ, div_pos hlog hδ, ?_⟩
  intro a b ha hb
  wlog hab : a ≤ b generalizing a b
  · have hh := this b a hb ha (le_of_not_ge hab)
    simpa only [pairEntropy_comm b a, add_comm b a, min_comm b a] using hh
  rw [min_eq_left hab, pairEntropy_eq ha hb]
  by_cases ht : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb']
  have ht' : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm ht)
  by_cases hsmall : a / (a + b) < δ
  · have hh := hclose (x := a / (a + b)) (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ha ht'.le)])
    rw [Real.dist_eq, Real.binEntropy_zero, sub_zero] at hh
    calc
      _ ≤ (a + b) * e := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh.le) ht'.le
      _ ≤ _ := by rw [mul_comm (a + b) e]; exact le_add_of_nonneg_right (by positivity)
  · have hh : Real.log 2 ≤ (Real.log 2 / δ) * (a / (a + b)) := by
      calc
        Real.log 2 = Real.log 2 / δ * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by positivity)
    calc
      _ ≤ (a + b) * Real.log 2 := mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two ht'.le
      _ ≤ (a + b) * (Real.log 2 / δ * (a / (a + b))) :=
        mul_le_mul_of_nonneg_left hh ht'.le
      _ = Real.log 2 / δ * a := by rw [← mul_assoc, mul_comm (a + b), mul_assoc, mul_div_cancel₀ _ ht]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/- Cylinder masses, their marginals, and convolution. -/

abbrev Word (n : ℕ) := Fin n → Bool

def takeWord (n : ℕ) (x : ℕ → Bool) : Word n := fun i => x i

noncomputable def mass (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) : ℝ :=
  μ.real (cyl w)

theorem cyl_eq {n : ℕ} (w : Word n) : cyl w = takeWord n ⁻¹' {w} := by
  ext x
  exact ⟨fun hx => funext hx, fun hx i => congrFun hx i⟩

theorem measurable_takeWord (n : ℕ) : Measurable (takeWord n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)

theorem measurable_cyl {n : ℕ} (w : Word n) : MeasurableSet (cyl w) := by
  rw [cyl_eq]
  exact measurable_takeWord n (measurableSet_singleton _)

theorem mass_nonneg (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) :
    0 ≤ mass μ w := ENNReal.toReal_nonneg

theorem sum_mass (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, mass μ w = 1 := by
  simp only [mass, cyl_eq]
  rw [sum_measureReal_preimage_singleton Finset.univ
    (fun w _ => measurable_takeWord n (measurableSet_singleton w))]
  simp

theorem mass_zero (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (w : Word 0) :
    mass μ w = 1 := by
  have h : cyl w = univ := eq_univ_of_forall (fun _ i => Fin.elim0 i)
  simp [mass, h]

theorem sum_word_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Word (n + 1) → M) :
    ∑ w, f w = ∑ w : Word n, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem sum_word_snoc {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Word (n + 1) → M) :
    ∑ w, f w = ∑ w : Word n, (f (Fin.snoc w true) + f (Fin.snoc w false)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem measurable_shift : Measurable shift :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)

theorem mass_cons (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) {n : ℕ} (w : Word n) :
    mass μ (Fin.cons true w) + mass μ (Fin.cons false w) = mass μ w := by
  have hd : Disjoint (cyl (Fin.cons true w)) (cyl (Fin.cons false w)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx0 := hx 0
    have hy0 := hy 0
    simp only [Fin.cons_zero] at hx0 hy0
    exact Bool.noConfusion (hx0.symm.trans hy0)
  have hset : cyl (Fin.cons true w) ∪ cyl (Fin.cons false w) = shift ⁻¹' cyl w := by
    ext x
    constructor
    · rintro (hx | hx) i <;>
        simpa only [Fin.cons_succ, Fin.val_succ, shift] using hx i.succ
    · intro hx
      have hex (b : Bool) (hb : x 0 = b) : x ∈ cyl (Fin.cons b w) :=
        fun i => Fin.cases (by simpa using hb) (fun j => by
          simpa only [Fin.cons_succ, Fin.val_succ, shift] using hx j) i
      cases h : x 0 with
      | false => exact Or.inr (hex false h)
      | true => exact Or.inl (hex true h)
  unfold mass
  rw [← measureReal_union hd (measurable_cyl _), hset,
    ← map_measureReal_apply measurable_shift (measurable_cyl _), hμ]

theorem mass_snoc (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {n : ℕ} (w : Word n) :
    mass μ (Fin.snoc w true) + mass μ (Fin.snoc w false) = mass μ w := by
  have hd : Disjoint (cyl (Fin.snoc w true)) (cyl (Fin.snoc w false)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx0 := hx (Fin.last n)
    have hy0 := hy (Fin.last n)
    simp only [Fin.snoc_last] at hx0 hy0
    exact Bool.noConfusion (hx0.symm.trans hy0)
  have hset : cyl (Fin.snoc w true) ∪ cyl (Fin.snoc w false) = cyl w := by
    ext x
    constructor
    · rintro (hx | hx) i <;>
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hx i.castSucc
    · intro hx
      have hex (b : Bool) (hb : x n = b) : x ∈ cyl (Fin.snoc w b) :=
        fun i => Fin.lastCases (by simpa using hb) (fun j => by
          simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hx j) i
      cases h : x n with
      | false => exact Or.inr (hex false h)
      | true => exact Or.inl (hex true h)
  unfold mass
  rw [← measureReal_union hd (measurable_cyl _), hset]

theorem cons_snoc {n : ℕ} (w : Word n) (a b : Bool) :
    Fin.cons (α := fun _ => Bool) a (Fin.snoc w b) =
      Fin.snoc (α := fun _ => Bool) (Fin.cons a w) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, show Fin.last (n + 1) = (Fin.last n).succ from rfl,
      Fin.cons_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.castSucc_zero, Fin.cons_zero]
    · rw [show k.succ.castSucc = k.castSucc.succ from rfl, Fin.cons_succ,
        Fin.snoc_castSucc, Fin.cons_succ]

def seqXor (p : (ℕ → Bool) × (ℕ → Bool)) : ℕ → Bool := fun n => xor (p.1 n) (p.2 n)

theorem measurable_seqXor : Measurable seqXor := by
  apply measurable_pi_lambda
  intro n
  have hpair : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) => (p.1 n, p.2 n)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  exact (Measurable.of_discrete (f := fun p : Bool × Bool => xor p.1 p.2)).comp hpair

theorem prob_conv (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (conv μ ν) := by
  constructor
  change ((μ.prod ν).map seqXor) univ = 1
  rw [Measure.map_apply measurable_seqXor MeasurableSet.univ]
  simp

theorem stationary_conv (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.map shift = μ) (hν : ν.map shift = ν) :
    (conv μ ν).map shift = conv μ ν := by
  change ((μ.prod ν).map seqXor).map shift = (μ.prod ν).map seqXor
  rw [Measure.map_map measurable_shift measurable_seqXor]
  have he : shift ∘ seqXor = seqXor ∘ Prod.map shift shift := rfl
  rw [he, ← Measure.map_map measurable_seqXor (measurable_shift.prodMap measurable_shift),
    ← Measure.map_prod_map _ _ measurable_shift measurable_shift, hμ, hν]

theorem conv_comm (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    conv μ ν = conv ν μ := by
  change (μ.prod ν).map seqXor = (ν.prod μ).map seqXor
  rw [← Measure.prod_swap, Measure.map_map measurable_seqXor measurable_swap]
  congr 1
  funext p n
  exact Bool.xor_comm _ _

def wordXor {n : ℕ} (u v : Word n) : Word n := fun i => xor (u i) (v i)

theorem wordXor_inv {n : ℕ} (u v : Word n) : wordXor u (wordXor u v) = v := by
  funext i
  change xor (u i) (xor (u i) (v i)) = v i
  cases u i <;> cases v i <;> rfl

def wordXorEquiv {n : ℕ} (u : Word n) : Word n ≃ Word n :=
  ⟨wordXor u, wordXor u, wordXor_inv u, wordXor_inv u⟩

theorem wordXor_cons {n : ℕ} (a b : Bool) (u v : Word n) :
    wordXor (Fin.cons a u) (Fin.cons b v) = Fin.cons (xor a b) (wordXor u v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [wordXor]

theorem mass_conv (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (w : Word n) :
    mass (conv μ ν) w = ∑ u, mass μ u * mass ν (wordXor u w) := by
  let rect (u : Word n) := cyl u ×ˢ cyl (wordXor u w)
  have hr : Pairwise (Function.onFun Disjoint rect) := by
    intro u v huv
    refine disjoint_left.mpr fun p hp hq => huv ?_
    exact funext fun i => (hp.1 i).symm.trans (hq.1 i)
  have hm (u : Word n) : MeasurableSet (rect u) :=
    (measurable_cyl _).prod (measurable_cyl _)
  have hset : seqXor ⁻¹' cyl w = ⋃ u, rect u := by
    ext p
    rw [cyl_eq, ← preimage_comp, mem_preimage, mem_singleton_iff, mem_iUnion]
    change wordXor (takeWord n p.1) (takeWord n p.2) = w ↔ ∃ u, p ∈ rect u
    constructor
    · intro hp
      refine ⟨takeWord n p.1, fun _ => rfl, ?_⟩
      rw [← hp, wordXor_inv]
      exact fun _ => rfl
    · rintro ⟨u, hpu, hpv⟩
      have hu : takeWord n p.1 = u := funext hpu
      have hv : takeWord n p.2 = wordXor u w := funext hpv
      rw [hu, hv, wordXor_inv]
  change ((μ.prod ν).map seqXor).real (cyl w) = _
  rw [map_measureReal_apply measurable_seqXor (measurable_cyl w), hset,
    measureReal_iUnion_fintype hr hm]
  apply Finset.sum_congr rfl
  intro u _
  simp [rect, mass, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/- Conditional entropies and their relation to the entropy rate. -/

noncomputable def bitMass (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) (b : Bool) : ℝ :=
  mass μ (Fin.cons b w)

theorem bitMass_nonneg (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) (b : Bool) :
    0 ≤ bitMass μ w b := mass_nonneg _ _

theorem sum_bitMass (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, (bitMass μ w true + bitMass μ w false) = 1 := by
  change (∑ w : Word n, (mass μ (Fin.cons true w) + mass μ (Fin.cons false w))) = 1
  rw [← sum_word_cons (fun w => mass μ w), sum_mass]

noncomputable def conditional (μ : Measure (ℕ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Word n, pairEntropy (bitMass μ w true) (bitMass μ w false)

noncomputable def uncertainty (μ : Measure (ℕ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Word n, min (bitMass μ w true) (bitMass μ w false)

theorem conditional_nonneg (μ : Measure (ℕ → Bool)) (n : ℕ) :
    0 ≤ conditional μ n :=
  Finset.sum_nonneg fun w _ => pairEntropy_nonneg (bitMass_nonneg μ w true)
    (bitMass_nonneg μ w false)

theorem sum_bitMass_log (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, (bitMass μ w true + bitMass μ w false) * Real.log 2 = Real.log 2 := by
  rw [← Finset.sum_mul, sum_bitMass, one_mul]

theorem conditional_le (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    conditional μ n ≤ Real.log 2 := by
  rw [← sum_bitMass_log μ n]
  exact Finset.sum_le_sum fun w _ =>
    pairEntropy_le (bitMass_nonneg μ w true) (bitMass_nonneg μ w false)

theorem conditional_antitone (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    Antitone (conditional μ) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold conditional
  rw [sum_word_snoc]
  apply Finset.sum_le_sum
  intro w _
  have hm (b : Bool) : bitMass μ (Fin.snoc w true) b + bitMass μ (Fin.snoc w false) b =
      bitMass μ w b := by
    simp only [bitMass, cons_snoc, mass_snoc]
  have hh := pairEntropy_add_le (bitMass_nonneg μ (Fin.snoc w true) true)
    (bitMass_nonneg μ (Fin.snoc w true) false)
    (bitMass_nonneg μ (Fin.snoc w false) true)
    (bitMass_nonneg μ (Fin.snoc w false) false)
  rwa [hm true, hm false] at hh

theorem block_sum (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (n : ℕ) :
    blockEntropy μ n = ∑ i ∈ Finset.range n, conditional μ i := by
  induction n with
  | zero =>
    change (∑ w : Word 0, Real.negMulLog (mass μ w)) = _
    simp [mass_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (∑ w : Word (n + 1), Real.negMulLog (mass μ w)) =
      (∑ w : Word n, Real.negMulLog (mass μ w)) + conditional μ n
    rw [sum_word_cons]
    simp only [conditional, pairEntropy, bitMass, mass_cons μ hμ, Finset.sum_sub_distrib]
    ring

theorem entropy_eq_inf (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) : entropy μ = ⨅ n, conditional μ n := by
  let L := ⨅ n, conditional μ n
  have hb : BddBelow (range (conditional μ)) := ⟨0, by
    rintro _ ⟨i, rfl⟩
    exact conditional_nonneg μ i⟩
  have hlow (n : ℕ) : L ≤ blockEntropy μ (n + 1) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), block_sum μ hμ]
    calc
      L * ((n : ℝ) + 1) = ∑ _i ∈ Finset.range (n + 1), L := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => ciInf_le hb i
  have ht : Tendsto (fun n : ℕ => blockEntropy μ (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
    have hh := (tendsto_atTop_ciInf (conditional_antitone μ) hb).cesaro
    refine (hh.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp [block_sum μ hμ, div_eq_mul_inv, mul_comm]
  have hb' : BddBelow (range (fun n : ℕ => blockEntropy μ (n + 1) / ((n : ℝ) + 1))) :=
    ⟨L, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (ciInf_le hb'))
    (le_ciInf hlow)

theorem entropy_le_conditional (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (n : ℕ) : entropy μ ≤ conditional μ n := by
  rw [entropy_eq_inf μ hμ]
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact conditional_nonneg μ i⟩ n

theorem exists_conditional_lt (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (hu : ¬ IsUniformBernoulli μ) :
    ∃ n, conditional μ n < Real.log 2 := by
  by_contra! hn
  have he (n : ℕ) (w : Word n) : bitMass μ w true = bitMass μ w false := by
    by_contra hne
    have hs : conditional μ n < ∑ u : Word n,
        (bitMass μ u true + bitMass μ u false) * Real.log 2 := by
      apply Finset.sum_lt_sum
        (fun u _ => pairEntropy_le (bitMass_nonneg μ u true) (bitMass_nonneg μ u false))
      exact ⟨w, Finset.mem_univ _, lt_of_le_of_ne
        (pairEntropy_le (bitMass_nonneg μ w true) (bitMass_nonneg μ w false))
        (fun h => hne (pairEntropy_eq_max (bitMass_nonneg μ w true) (bitMass_nonneg μ w false) h))⟩
    rw [sum_bitMass_log] at hs
    exact (not_lt_of_ge (hn n)) hs
  apply hu
  change ∀ n (w : Word n), mass μ w = (1 / 2 : ℝ) ^ n
  intro n
  induction n with
  | zero => intro w; rw [mass_zero, pow_zero]
  | succ n ih =>
    intro w
    obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective w
    change bitMass μ u b = _
    have hsum : bitMass μ u true + bitMass μ u false = (1 / 2 : ℝ) ^ n :=
      (mass_cons μ hμ u).trans (ih u)
    rw [pow_succ]
    cases b <;> linarith [he n u]

theorem uncertainty_pos_uniform (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (hp : 0 < entropy μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n, κ ≤ uncertainty μ n := by
  obtain ⟨K, hK, hb⟩ := pairEntropy_le_error (entropy μ / 2) (by positivity)
  refine ⟨(entropy μ / 2) / K, by positivity, fun n => (div_le_iff₀ hK).2 ?_⟩
  have h := Finset.sum_le_sum
    (fun (w : Word n) (_ : w ∈ Finset.univ) =>
      hb _ _ (bitMass_nonneg μ w true) (bitMass_nonneg μ w false))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_bitMass, mul_one] at h
  change conditional μ n ≤ entropy μ / 2 + K * uncertainty μ n at h
  linarith [entropy_le_conditional μ hμ n]

/- A positive entropy gain uniform in the length of the conditioning word. -/

theorem bitMass_conv_true (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (z : Word n) :
    bitMass (conv μ ν) z true =
      ∑ u : Word n, (bitMass μ u true * bitMass ν (wordXor u z) false +
        bitMass μ u false * bitMass ν (wordXor u z) true) := by
  rw [bitMass, mass_conv, sum_word_cons]
  simp only [wordXor_cons]
  rfl

theorem bitMass_conv_false (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (z : Word n) :
    bitMass (conv μ ν) z false =
      ∑ u : Word n, (bitMass μ u true * bitMass ν (wordXor u z) true +
        bitMass μ u false * bitMass ν (wordXor u z) false) := by
  rw [bitMass, mass_conv, sum_word_cons]
  simp only [wordXor_cons]
  rfl

theorem sum_mix_bound (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    conditional μ n + 2 * uncertainty ν n * (Real.log 2 - conditional μ n) ≤
      conditional (conv μ ν) n := by
  let a (u : Word n) := bitMass μ u true
  let b (u : Word n) := bitMass μ u false
  let c (v : Word n) := bitMass ν v true
  let d (v : Word n) := bitMass ν v false
  let f u v := a u * c v + b u * d v
  let g u v := a u * d v + b u * c v
  let base u := pairEntropy (a u) (b u)
  let loss u := (a u + b u) * Real.log 2 - base u
  have hf (u v : Word n) : 0 ≤ f u v :=
    add_nonneg (mul_nonneg (bitMass_nonneg μ u true) (bitMass_nonneg ν v true))
      (mul_nonneg (bitMass_nonneg μ u false) (bitMass_nonneg ν v false))
  have hg (u v : Word n) : 0 ≤ g u v :=
    add_nonneg (mul_nonneg (bitMass_nonneg μ u true) (bitMass_nonneg ν v false))
      (mul_nonneg (bitMass_nonneg μ u false) (bitMass_nonneg ν v true))
  have hcoarse (z : Word n) :
      ∑ u : Word n, pairEntropy (f u (wordXor u z)) (g u (wordXor u z)) ≤
        pairEntropy (bitMass (conv μ ν) z true) (bitMass (conv μ ν) z false) := by
    rw [pairEntropy_comm, bitMass_conv_true, bitMass_conv_false]
    exact sum_pairEntropy_le Finset.univ (fun u => f u (wordXor u z))
      (fun u => g u (wordXor u z)) (fun u _ => hf u _) (fun u _ => hg u _)
  have hrow (u : Word n) :
      base u + 2 * uncertainty ν n * loss u ≤ ∑ v : Word n, pairEntropy (f u v) (g u v) := by
    have hsum (v : Word n) :
        (c v + d v) * base u + 2 * min (c v) (d v) * loss u ≤
          pairEntropy (f u v) (g u v) :=
      xor_pairEntropy_le (bitMass_nonneg μ u true) (bitMass_nonneg μ u false)
        (bitMass_nonneg ν v true) (bitMass_nonneg ν v false)
    have hcon := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hsum v)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hcon
    have hc : ∑ v : Word n, (c v + d v) = 1 := sum_bitMass ν n
    rw [hc, one_mul] at hcon
    exact hcon
  have hsumloss : ∑ u : Word n, loss u = Real.log 2 - conditional μ n := by
    change (∑ u : Word n, ((a u + b u) * Real.log 2 - base u)) = _
    rw [Finset.sum_sub_distrib]
    exact congrArg (fun x => x - conditional μ n) (sum_bitMass_log μ n)
  calc
    _ = ∑ u : Word n, (base u + 2 * uncertainty ν n * loss u) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumloss]
      rfl
    _ ≤ ∑ u : Word n, ∑ v : Word n, pairEntropy (f u v) (g u v) :=
      Finset.sum_le_sum fun u _ => hrow u
    _ = ∑ z : Word n, ∑ u : Word n,
          pairEntropy (f u (wordXor u z)) (g u (wordXor u z)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun z u : Word n => pairEntropy (f u (wordXor u z)) (g u (wordXor u z)))]
      apply Finset.sum_congr rfl
      intro u _
      exact ((wordXorEquiv u).sum_comp fun v => pairEntropy (f u v) (g u v)).symm
    _ ≤ conditional (conv μ ν) n := Finset.sum_le_sum fun z _ => hcoarse z

theorem entropy_lt_conv (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ.map shift = μ) (hν : ν.map shift = ν)
    (hp : 0 < entropy ν) (hu : ¬ IsUniformBernoulli μ) :
    entropy μ < entropy (conv μ ν) := by
  let : IsProbabilityMeasure (conv μ ν) := prob_conv μ ν
  obtain ⟨k, hk⟩ := exists_conditional_lt μ hμ hu
  obtain ⟨κ, hκ, hunc⟩ := uncertainty_pos_uniform ν hν hp
  let δ := 2 * κ * (Real.log 2 - conditional μ k)
  have hδ : 0 < δ := mul_pos (by positivity) (sub_pos.mpr hk)
  have hlarge (n : ℕ) (hn : k ≤ n) : entropy μ + δ ≤ conditional (conv μ ν) n := by
    have hdef : Real.log 2 - conditional μ k ≤ Real.log 2 - conditional μ n :=
      sub_le_sub_left (conditional_antitone μ hn) _
    have hgain : δ ≤ 2 * uncertainty ν n * (Real.log 2 - conditional μ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hunc n) (by norm_num)) hdef
        (sub_nonneg.mpr hk.le) (mul_nonneg (by norm_num) (hκ.le.trans (hunc n)))
    exact (add_le_add (entropy_le_conditional μ hμ n) hgain).trans (sum_mix_bound μ ν n)
  have hall (n : ℕ) : entropy μ + δ ≤ conditional (conv μ ν) n :=
    (hlarge (max k n) (le_max_left _ _)).trans
      (conditional_antitone (conv μ ν) (le_max_right _ _))
  rw [entropy_eq_inf _ (stationary_conv μ ν hμ hν)]
  exact (lt_add_of_pos_right _ hδ).trans_le (le_ciInf hall)

end Mo208345

theorem OMA.solution : type_of% @OMA.S_mo_208345.main := by
  intro μ ν hprobμ hprobν hμ hν hpμ hpν huμ huν
  let := hprobμ
  let := hprobν
  apply max_lt
  · exact Mo208345.entropy_lt_conv μ ν hμ hν hpν huμ
  · rw [Mo208345.conv_comm μ ν]
    exact Mo208345.entropy_lt_conv ν μ hν hμ hpμ huν
