import OMAStatements.S_mo_385568

/-!
Proof for MathOverflow 385568. The example is the suspension flow with constant roof 1 over
the two-sided fair-coin Bernoulli shift, written on `(ℤ → Bool) × ℝ`: a point `(ω, u)` moves
its phase `u` at unit speed inside its unit strip `[⌊u⌋, ⌊u⌋ + 1)`, and the sequence `ω` is
shifted once each time the phase wraps around. The invariant probability is the fair-coin
measure times Lebesgue measure on `[0, 1)`.
* Measure preservation: integer times act by the shift (product-measure reindexing); a time
  `r` in `[0, 1)` cuts `[0, 1)` at `1 - r` and moves the two pieces by translations.
* Entropy: the time-one map is the shift times the identity, and the partition by the zeroth
  coin gives `2ⁿ` cylinder cells of measure `2⁻ⁿ`, so the join entropy is `n log 2`.
* No mixing: the set `A` where the fractional phase is below `1/2` is sent to its complement
  by time `1/2` and fixed by integer times, so any invariant probability gives `A` mass `1/2`
  and the correlation along integer times stays at `1/2`, not `1/4`.
-/

namespace MO385568
open MeasureTheory Filter Topology OMA.S_mo_385568

abbrev Ω := ℤ → Bool

def shiftBy (n : ℤ) (ω : Ω) : Ω := fun i => ω (i + n)

lemma shiftBy_shiftBy (m n : ℤ) (ω : Ω) : shiftBy m (shiftBy n ω) = shiftBy (n + m) ω := by
  funext i; simp only [shiftBy]; congr 1; ring

lemma shiftBy_zero : shiftBy 0 = id := by funext ω i; simp [shiftBy]

lemma measurable_shiftBy (n : ℤ) : Measurable (shiftBy n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i + n)

noncomputable def coin : Measure Bool := (2:ENNReal)⁻¹ • Measure.count

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  simp [coin]

instance : IsProbabilityMeasure coin := by
  constructor
  have : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _), coin_singleton, coin_singleton]
  exact ENNReal.inv_two_add_inv_two

noncomputable def bern : Measure Ω := Measure.infinitePi (fun _ : ℤ => coin)

instance : IsProbabilityMeasure bern := by unfold bern; infer_instance

lemma map_shiftBy (n : ℤ) : bern.map (shiftBy n) = bern := by
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => coin) (Equiv.addRight n).symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight n).symm : Ω → Ω)
      = shiftBy n := by
    funext ω i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, shiftBy]
  rw [e] at h
  exact h

lemma mp_shiftBy (n : ℤ) : MeasurePreserving (shiftBy n) bern bern :=
  ⟨measurable_shiftBy n, map_shiftBy n⟩

noncomputable def lam : Measure ℝ := volume.restrict (Set.Ico (0:ℝ) 1)

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

noncomputable def μ0 : Measure (Ω × ℝ) := bern.prod lam

noncomputable def flow (t : ℝ) (x : Ω × ℝ) : Ω × ℝ :=
  (shiftBy (⌊x.2 + t⌋ - ⌊x.2⌋) x.1, (⌊x.2⌋ : ℝ) + Int.fract (x.2 + t))

lemma flow_zero : flow 0 = id := by
  funext x
  simp [flow, shiftBy_zero, Int.floor_add_fract]

lemma flow_add (s t : ℝ) : flow (s + t) = flow s ∘ flow t := by
  funext x
  obtain ⟨ω, u⟩ := x
  simp only [flow, Function.comp]
  have h1 : ⌊(⌊u⌋ : ℝ) + Int.fract (u + t)⌋ = ⌊u⌋ := by
    rw [Int.floor_intCast_add, Int.floor_fract, add_zero]
  have key : (⌊u⌋ : ℝ) + Int.fract (u + t) + s = (u + (s + t)) + ((⌊u⌋ - ⌊u + t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h1, key, Int.floor_add_intCast, Int.fract_add_intCast, shiftBy_shiftBy]
  congr 2
  ring

lemma flow_int (n : ℤ) (x : Ω × ℝ) : flow n x = (shiftBy n x.1, x.2) := by
  simp only [flow, Int.floor_add_intCast, Int.fract_add_intCast, Int.floor_add_fract]
  congr 2
  ring

lemma flow_nat (n : ℕ) (x : Ω × ℝ) : flow n x = (shiftBy n x.1, x.2) := by
  have := flow_int n x
  simpa using this

lemma measurable_flow (t : ℝ) : Measurable (flow t) := by
  have hk : Measurable (fun u : ℝ => ⌊u + t⌋ - ⌊u⌋) :=
    (measurable_of_countable (fun p : ℤ × ℤ => p.1 - p.2)).comp
      ((Int.measurable_floor.comp (measurable_id.add_const t)).prodMk Int.measurable_floor)
  have hF : Measurable (fun p : Ω × ℤ => shiftBy p.2 p.1) :=
    measurable_from_prod_countable_left (fun n => measurable_shiftBy n)
  refine Measurable.prodMk ?_ ?_
  · exact hF.comp (measurable_fst.prodMk (hk.comp measurable_snd))
  · exact ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp measurable_snd)).add ((measurable_snd.add_const t).fract)

lemma ae_snd_mem {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(bern.prod (volume.restrict S)), x.2 ∈ S := by
  rw [ae_iff]
  have : {x : Ω × ℝ | ¬ x.2 ∈ S} = Set.univ ×ˢ Sᶜ := by ext x; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply' hS]
  simp

lemma map_translate (a b r : ℝ) :
    (volume.restrict (Set.Ico a b)).map (· + r) = volume.restrict (Set.Ico (a + r) (b + r)) := by
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) (measurable_add_const r)
    (measurableSet_Ico (a := a + r) (b := b + r))
  rw [map_add_right_eq_self] at h
  have hp : (fun x : ℝ => x + r) ⁻¹' Set.Ico (a + r) (b + r) = Set.Ico a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hp] at h
  exact h.symm

lemma mp_flow_frac (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : MeasurePreserving (flow r) μ0 μ0 := by
  refine ⟨measurable_flow r, ?_⟩
  have split1 : lam = volume.restrict (Set.Ico 0 (1 - r)) + volume.restrict (Set.Ico (1 - r) 1) := by
    rw [lam, ← Measure.restrict_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have split2 : lam = volume.restrict (Set.Ico 0 r) + volume.restrict (Set.Ico r 1) := by
    rw [lam, ← Measure.restrict_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have A1 : (bern.prod (volume.restrict (Set.Ico 0 (1 - r)))).map (flow r)
      = bern.prod (volume.restrict (Set.Ico r 1)) := by
    have hae : flow r =ᵐ[bern.prod (volume.restrict (Set.Ico 0 (1 - r)))]
        Prod.map id (· + r) := by
      filter_upwards [ae_snd_mem (measurableSet_Ico (a := (0:ℝ)) (b := 1 - r))] with x hx
      obtain ⟨ω, u⟩ := x
      simp only [Set.mem_Ico] at hx
      have f0 : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, by linarith⟩
      have f1 : ⌊u + r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
      have f2 : Int.fract (u + r) = u + r := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      simp [flow, f0, f1, f2, shiftBy_zero]
    rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ measurable_id (measurable_add_const r),
      Measure.map_id, map_translate]
    simp
  have A2 : (bern.prod (volume.restrict (Set.Ico (1 - r) 1))).map (flow r)
      = bern.prod (volume.restrict (Set.Ico 0 r)) := by
    have hae : flow r =ᵐ[bern.prod (volume.restrict (Set.Ico (1 - r) 1))]
        Prod.map (shiftBy 1) (· + (r - 1)) := by
      filter_upwards [ae_snd_mem (measurableSet_Ico (a := 1 - r) (b := (1:ℝ)))] with x hx
      obtain ⟨ω, u⟩ := x
      simp only [Set.mem_Ico] at hx
      have f0 : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, hx.2⟩
      have f1 : ⌊u + r⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have f2 : Int.fract (u + r) = u + (r - 1) := by rw [Int.fract, f1]; push_cast; ring
      simp [flow, f0, f1, f2]
    rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ (measurable_shiftBy 1)
      (measurable_add_const (r - 1)), map_shiftBy, map_translate]
    congr 2 <;> ring
  conv_lhs => rw [μ0, split1, Measure.prod_add, Measure.map_add _ _ (measurable_flow r), A1, A2]
  conv_rhs => rw [μ0, split2, Measure.prod_add]
  rw [add_comm]

lemma mp_flow_int (n : ℤ) : MeasurePreserving (flow n) μ0 μ0 := by
  have : flow n = Prod.map (shiftBy n) id := funext fun x => flow_int n x
  rw [this]
  exact (mp_shiftBy n).prod (MeasurePreserving.id lam)

lemma mp_flow (t : ℝ) : MeasurePreserving (flow t) μ0 μ0 := by
  have h := flow_add (Int.fract t) (⌊t⌋ : ℝ)
  rw [Int.fract_add_floor] at h
  rw [h]
  exact (mp_flow_frac _ (Int.fract_nonneg t) (Int.fract_lt_one t)).comp (mp_flow_int ⌊t⌋)

lemma iter_flow_one (i : ℕ) (x : Ω × ℝ) : (flow 1)^[i] x = (shiftBy i x.1, x.2) := by
  induction i generalizing x with
  | zero => simp [shiftBy_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    have := flow_int 1 x
    simp only [Int.cast_one] at this
    rw [this, shiftBy_shiftBy]
    push_cast
    rw [add_comm]

def emb (n : ℕ) : Fin n ↪ ℤ := ⟨fun i => ((i : ℕ) : ℤ), Nat.cast_injective.comp Fin.val_injective⟩

lemma emb_apply {n : ℕ} (i : Fin n) : emb n i = ((i : ℕ) : ℤ) := rfl

lemma emb_eq {n : ℕ} {i j : Fin n} (h : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ)) : i = j :=
  Fin.ext (Nat.cast_injective h)

lemma cyl_measure (n : ℕ) (w : Fin n → Bool) :
    bern {ω | ∀ i : Fin n, ω (i : ℤ) = w i} = (2⁻¹ : ENNReal) ^ n := by
  classical
  let t : ℤ → Set Bool := fun j => {b | ∀ i : Fin n, ((i : ℕ) : ℤ) = j → b = w i}
  have hset : {ω : Ω | ∀ i : Fin n, ω (i : ℤ) = w i} =
      Set.pi ((Finset.univ.map (emb n) : Finset ℤ) : Set ℤ) t := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Set.mem_range, emb_apply, t]
    constructor
    · rintro h j ⟨i, rfl⟩ i' hi'
      rw [emb_eq hi']; exact h i
    · intro h i
      exact h _ ⟨i, rfl⟩ i rfl
  have ht : ∀ i : Fin n, t ((i : ℕ) : ℤ) = {w i} := by
    intro i
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, t]
    constructor
    · intro h; exact h i rfl
    · rintro rfl i' hi'
      rw [emb_eq hi']
  rw [hset, bern, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    simp only [emb_apply, ht, coin_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro j _; exact (Set.toFinite _).measurableSet

instance : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance

lemma cell_eq (n : ℕ) (w : Fin n → Bool) :
    {x : Ω × ℝ | ∀ i : Fin n, ((flow 1)^[(i : ℕ)] x).1 0 = w i}
      = {ω : Ω | ∀ i : Fin n, ω (i : ℤ) = w i} ×ˢ Set.univ := by
  ext x
  simp [iter_flow_one, shiftBy]

lemma joinEntropy_eq (n : ℕ) :
    joinEntropy μ0 (flow 1) (fun x => x.1 0) n = n * Real.log 2 := by
  unfold joinEntropy
  have hc : ∀ w : Fin n → Bool,
      μ0.real {x | ∀ i : Fin n, ((flow 1)^[(i : ℕ)] x).1 0 = w i} = (2⁻¹ : ℝ) ^ n := by
    intro w
    rw [Measure.real, cell_eq, μ0, Measure.prod_prod, cyl_measure, measure_univ, mul_one,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_pow, Real.log_inv]
  push_cast
  have : (2:ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (n * Real.log 2) * this

lemma entropy_rate :
    Tendsto (fun n : ℕ => joinEntropy μ0 (flow 1) (fun x => x.1 0) n / n) atTop
      (𝓝 (Real.log 2)) := by
  apply (tendsto_const_nhds (x := Real.log 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [joinEntropy_eq]; field_simp

lemma fract_half (u : ℝ) : Int.fract (u + 1/2) < 1/2 ↔ 1/2 ≤ Int.fract u := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  by_cases h : Int.fract u < 1/2
  · have e : Int.fract (u + 1/2) = Int.fract u + 1/2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊u⌋, by rw [Int.fract]; ring⟩
    rw [e]; constructor <;> intro <;> linarith
  · have e : Int.fract (u + 1/2) = Int.fract u - 1/2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊u⌋ + 1, by rw [Int.fract]; push_cast; ring⟩
    rw [e]; constructor <;> intro <;> linarith

def phaseA : Set (Ω × ℝ) := {x | Int.fract x.2 < 1/2}

lemma measurableSet_phaseA : MeasurableSet phaseA :=
  measurableSet_lt measurable_snd.fract measurable_const

lemma pre_half : flow (1/2) ⁻¹' phaseA = phaseAᶜ := by
  ext x
  simp only [phaseA, flow, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_compl_iff,
    Int.fract_intCast_add, Int.fract_fract, fract_half, not_lt]

lemma pre_nat (n : ℕ) : flow n ⁻¹' phaseA = phaseA := by
  ext x
  simp [phaseA, flow_nat]

lemma no_mix (ν : Measure (Ω × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ t, MeasurePreserving (flow t) ν ν) : ¬ IsMixing ν flow := by
  intro hmix
  have hA := measurableSet_phaseA
  have e1 : ν.real phaseAᶜ = ν.real phaseA := by
    rw [← pre_half]; exact (h (1/2)).measureReal_preimage hA.nullMeasurableSet
  have e2 := measureReal_add_measureReal_compl (μ := ν) hA
  have hu : ν.real Set.univ = 1 := by simp [Measure.real]
  rw [hu] at e2
  have half : ν.real phaseA = 1/2 := by linarith
  have lim := (hmix phaseA phaseA hA hA).comp tendsto_natCast_atTop_atTop
  have const : (fun t => ν.real (phaseA ∩ flow t ⁻¹' phaseA)) ∘ (Nat.cast : ℕ → ℝ)
      = fun _ => ν.real phaseA := by
    funext n; simp [Function.comp, pre_nat]
  rw [const] at lim
  have := tendsto_nhds_unique tendsto_const_nhds lim
  rw [half] at this; norm_num at this

lemma no_mix_region (S : Set (Ω × ℝ)) (hS : MeasurableSet S) (hinv : ∀ t, flow t ⁻¹' S = S)
    (h0 : μ0 S ≠ 0) : ¬ IsMixing ((μ0 S)⁻¹ • μ0.restrict S) flow := by
  have : IsProbabilityMeasure ((μ0 S)⁻¹ • μ0.restrict S) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  apply no_mix
  intro t
  have := (mp_flow t).restrict_preimage hS
  rw [hinv t] at this
  exact this.smul_measure _

theorem solution : ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : ℝ → X → X),
    IsProbabilityMeasure μ ∧ IsMPFlow μ T ∧
    (∃ p : X → Bool, Measurable p ∧
      Tendsto (fun n : ℕ => joinEntropy μ (T 1) p n / n) atTop (𝓝 (Real.log 2))) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → (∀ t, MeasurePreserving (T t) ν ν) →
      ¬ IsMixing ν T) ∧
    (∀ S : Set X, MeasurableSet S → (∀ t, T t ⁻¹' S = S) → μ S ≠ 0 →
      ¬ IsMixing ((μ S)⁻¹ • μ.restrict S) T) :=
  ⟨Ω × ℝ, inferInstance, μ0, flow, inferInstance, ⟨flow_zero, flow_add, mp_flow⟩,
    ⟨fun x => x.1 0, (measurable_pi_apply 0).comp measurable_fst, entropy_rate⟩,
    fun ν _ h => no_mix ν h, no_mix_region⟩

end MO385568

open MO385568 in
theorem OMA.solution : type_of% @OMA.S_mo_385568.main := MO385568.solution
