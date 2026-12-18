import OMAReductions.R_arxiv_2107_09838_R1

-- Step H2 of arxiv-2107.09838.R1
-- Credit: @BeiningWu

namespace FKGGridApproximation

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

-- Half-open boxes partition the cube up to a null set. Their two corners bound the integral.

private noncomputable def lower {k N : ℕ} (a : Fin k → Fin N) : Fin k → ℝ :=
  fun i ↦ ((a i : ℕ) : ℝ) / (N : ℝ)

private noncomputable def upper {k N : ℕ} (a : Fin k → Fin N) : Fin k → ℝ :=
  fun i ↦ (((a i : ℕ) : ℝ) + 1) / (N : ℝ)

private noncomputable def cell {k N : ℕ} (a : Fin k → Fin N) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (lower a i) (upper a i)

private theorem lower_mem {k N : ℕ} (a : Fin k → Fin N) : lower a ∈ Set.Icc 0 1 := by
  constructor
  · intro i
    exact div_nonneg (by positivity) (by positivity)
  · intro i
    by_cases hN : N = 0
    · exact False.elim (by simpa [hN] using (a i).isLt)
    · have hN' : (0 : ℝ) < N := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      apply (div_le_iff₀ hN').2
      simp [(a i).isLt.le]

private theorem upper_mem {k N : ℕ} (a : Fin k → Fin N) : upper a ∈ Set.Icc 0 1 := by
  constructor
  · intro i
    exact div_nonneg (by positivity) (by positivity)
  · intro i
    have hN : 0 < N := Nat.zero_lt_of_lt (a i).isLt
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    apply (div_le_iff₀ hN').2
    simpa using (show ((a i : ℕ) : ℝ) + 1 ≤ N by
      exact_mod_cast Nat.succ_le_iff.mpr (a i).isLt)

private theorem lower_le_upper {k N : ℕ} (a : Fin k → Fin N) : lower a ≤ upper a := by
  intro i
  exact div_le_div_of_nonneg_right (by simp) (by positivity)

private theorem cell_mem_iff {k N : ℕ} {a : Fin k → Fin N} {x : Fin k → ℝ} :
    x ∈ cell a ↔ ∀ i, lower a i ≤ x i ∧ x i < upper a i := by
  simp [cell]

private theorem cell_subset {k N : ℕ} (a : Fin k → Fin N) :
    cell a ⊆ Set.Icc 0 1 := by
  intro x hx
  have hx' := cell_mem_iff.mp hx
  exact ⟨fun i ↦ (lower_mem a).1 i |>.trans (hx' i).1,
    fun i ↦ (hx' i).2.le.trans ((upper_mem a).2 i)⟩

private theorem measurableSet_cell {k N : ℕ} (a : Fin k → Fin N) : MeasurableSet (cell a) :=
  (measurableSet_pi countable_univ).2 (Or.inl fun _ _ ↦ measurableSet_Ico)

private theorem volume_cell {k N : ℕ} (a : Fin k → Fin N) :
    (volume (cell a)).toReal = 1 / (N : ℝ)^k := by
  rw [cell, Real.volume_pi_Ico_toReal (lower_le_upper a)]
  have hwidth (i : Fin k) : upper a i - lower a i = 1 / (N : ℝ) := by
    simp only [upper, lower, ← sub_div, add_sub_cancel_left]
  simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]

private theorem finite_cell {k N : ℕ} (a : Fin k → Fin N) :
    volume (cell a) ≠ ∞ := by
  rw [cell, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top)

private theorem pairwise_disjoint_cell {k N : ℕ} :
    Pairwise (fun a b : Fin k → Fin N ↦ Disjoint (cell a) (cell b)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  apply hab
  funext i
  have ha' := cell_mem_iff.mp ha i
  have hb' := cell_mem_iff.mp hb i
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt (a i).isLt
  have ha₁ := (div_le_iff₀ hN).mp ha'.1
  have hb₁ := (div_le_iff₀ hN).mp hb'.1
  have ha₂ := (lt_div_iff₀ hN).mp ha'.2
  have hb₂ := (lt_div_iff₀ hN).mp hb'.2
  apply Fin.ext
  apply le_antisymm
  · have h : ((a i : ℕ) : ℝ) < ((b i : ℕ) : ℝ) + 1 := ha₁.trans_lt hb₂
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  · have h : ((b i : ℕ) : ℝ) < ((a i : ℕ) : ℝ) + 1 := hb₁.trans_lt ha₂
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

private theorem iUnion_cell {k N : ℕ} (hN : 0 < N) :
    (⋃ a : Fin k → Fin N, cell a) = Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (0 : ℝ) 1) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  constructor
  · rintro ⟨a, ha⟩ i
    have hh := cell_mem_iff.mp ha i
    exact ⟨((lower_mem a).1 i).trans hh.1, hh.2.trans_le ((upper_mem a).2 i)⟩
  · intro hx
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h0 (i : Fin k) : 0 ≤ x i * N := mul_nonneg (hx i).1 hN'.le
    let a : Fin k → Fin N := fun i ↦ ⟨⌊x i * (N : ℝ)⌋₊,
      (Nat.floor_lt (h0 i)).2 (by simpa using mul_lt_mul_of_pos_right (hx i).2 hN')⟩
    refine ⟨a, cell_mem_iff.mpr fun i ↦ ⟨?_, ?_⟩⟩
    · exact (div_le_iff₀ hN').2 (Nat.floor_le (h0 i))
    · exact (lt_div_iff₀ hN').2 (Nat.lt_floor_add_one _)

private theorem integrable_cell {k N : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hmeas : Measurable h) (hnonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ h x)
    (hanti : AntitoneOn h (Set.Icc 0 1)) (a : Fin k → Fin N) : IntegrableOn h (cell a) := by
  have hc : IntegrableOn (fun _ : Fin k → ℝ ↦ h 0) (cell a) :=
    integrableOn_const (finite_cell a)
  apply hc.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_cell a)] with x hx
  have hx' := cell_subset a hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x hx')]
  exact hanti (by simp) hx' hx'.1

private theorem integral_cells {k N : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hN : 0 < N) (hmeas : Measurable h)
    (hnonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ h x) (hanti : AntitoneOn h (Set.Icc 0 1)) :
    (∫ x in Set.Icc (0 : Fin k → ℝ) 1, h x) =
      ∑ a : Fin k → Fin N, ∫ x in cell a, h x := by
  rw [← integral_iUnion_fintype measurableSet_cell pairwise_disjoint_cell
    (integrable_cell hmeas hnonneg hanti), iUnion_cell hN]
  exact setIntegral_congr_set (by
    simpa only [volume_pi, Pi.zero_apply, Pi.one_apply] using
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
        (f := 0) (g := 1)).symm)

private theorem integral_sandwich {k N : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hN : 0 < N) (hmeas : Measurable h)
    (hnonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ h x) (hanti : AntitoneOn h (Set.Icc 0 1)) :
    (∑ a : Fin k → Fin N, h (upper a)) / (N : ℝ)^k ≤
      (∫ x in Set.Icc (0 : Fin k → ℝ) 1, h x) ∧
    (∫ x in Set.Icc (0 : Fin k → ℝ) 1, h x) ≤
      (∑ a : Fin k → Fin N, h (lower a)) / (N : ℝ)^k := by
  rw [integral_cells hN hmeas hnonneg hanti, Finset.sum_div, Finset.sum_div]
  have hi (a : Fin k → Fin N) := integrable_cell hmeas hnonneg hanti a
  have hconst (a : Fin k → Fin N) (c : ℝ) :
      (∫ _ in cell a, c) = c / (N : ℝ)^k := by
    rw [setIntegral_const, Measure.real, volume_cell a, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    rw [← hconst a (h (upper a))]
    apply setIntegral_mono_on (integrableOn_const (finite_cell a)) (hi a) (measurableSet_cell a)
    intro x hx
    exact hanti (cell_subset a hx) (upper_mem a) (fun i ↦ (cell_mem_iff.mp hx i).2.le)
  · apply Finset.sum_le_sum
    intro a _
    rw [← hconst a (h (lower a))]
    apply setIntegral_mono_on (hi a) (integrableOn_const (finite_cell a)) (measurableSet_cell a)
    intro x hx
    exact hanti (lower_mem a) (cell_subset a hx) (fun i ↦ (cell_mem_iff.mp hx i).1)

-- Translate the interior grid by one in each coordinate. The boundary lies in k coordinate slices.
private theorem grid_slice_card {k N : ℕ} (i : Fin k) (z : Fin N) :
    ((univ : Finset (Fin k → Fin N)).filter (fun a => a i = z)).card =
      N ^ (k - 1) := by
  classical
  let e : {a : Fin k → Fin N // a i = z} ≃ ({j : Fin k // j ≠ i} → Fin N) :=
    { toFun := fun a j => a.1 j
      invFun := fun b => ⟨fun j => if hj : j = i then z else b ⟨j, hj⟩, by simp⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext j
        by_cases hj : j = i
        · subst j
          simpa using a.2.symm
        · simp [hj]
      right_inv := by
        intro b
        funext j
        simp [j.2] }
  rw [← Fintype.card_subtype (fun a : Fin k → Fin N => a i = z),
    Fintype.card_congr e, Fintype.card_fun]
  simp only [Fintype.card_subtype_compl (fun j : Fin k => j = i), Fintype.card_subtype_eq,
    Fintype.card_fin]

private theorem grid_gap {k N : ℕ} (hN : 0 < N) (h : (Fin k → ℝ) → ℝ)
    (h_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ h x) (h_anti : AntitoneOn h (Set.Icc 0 1)) :
    (∑ a : Fin k → Fin N, h (lower a)) - ∑ a : Fin k → Fin N, h (upper a) ≤
      (k : ℝ) * h 0 * (N : ℝ) ^ (k - 1) := by
  classical
  let z : Fin N := ⟨0, hN⟩
  let B := (Finset.univ : Finset (Fin k)).biUnion
    (fun i => (Finset.univ : Finset (Fin k → Fin N)).filter (fun a => a i = z))
  let I := (Finset.univ : Finset (Fin k → Fin N)) \ B
  have hcB : B.card ≤ k * N ^ (k - 1) := by
    dsimp only [B]
    have hb := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin k))
      (fun i => (Finset.univ : Finset (Fin k → Fin N)).filter (fun a => a i = z))
      (N ^ (k - 1)) (fun i _ => (grid_slice_card i z).le)
    simpa only [Finset.card_univ, Fintype.card_fin] using hb
  have hpos (a : Fin k → Fin N) (ha : a ∈ I) (i : Fin k) : 0 < (a i).val := by
    by_contra! hzero
    have hei : a i = z := Fin.ext (by dsimp [z]; omega)
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩⟩)
  let shift (a : Fin k → Fin N) (i : Fin k) : Fin N :=
    ⟨(a i).val - 1, (Nat.sub_le ..).trans_lt (a i).isLt⟩
  have hshiftInj : Set.InjOn shift I := by
    intro a ha b hb he
    funext i
    apply Fin.ext
    have hval := congrArg (fun g : Fin k → Fin N => (g i).val) he
    change (a i).val - 1 = (b i).val - 1 at hval
    have ha' := hpos a ha i
    have hb' := hpos b hb i
    omega
  have hshiftEq (a : Fin k → Fin N) (ha : a ∈ I) : upper (shift a) = lower a := by
    funext i
    have hval : (a i).val - 1 + 1 = (a i).val := by have := hpos a ha i; omega
    change ((((a i).val - 1 : ℕ) : ℝ) + 1) / (N : ℝ) = ((a i).val : ℝ) / (N : ℝ)
    norm_cast
    rw [hval]
  have hI :
      (∑ a ∈ I, h (lower a)) ≤ ∑ a : Fin k → Fin N, h (upper a) := by
    calc
      (∑ a ∈ I, h (lower a)) = ∑ a ∈ I, h (upper (shift a)) := by
        exact Finset.sum_congr rfl fun a ha => congrArg h (hshiftEq a ha).symm
      _ = ∑ a ∈ I.image shift, h (upper a) := by rw [Finset.sum_image hshiftInj]
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => h_nonneg _ (upper_mem a))
  have hzero : (0 : Fin k → ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, fun _ => zero_le_one⟩
  have hB :
      (∑ a ∈ B, h (lower a)) ≤ (B.card : ℝ) * h 0 := by
    calc
      _ ≤ ∑ _a ∈ B, h 0 :=
        Finset.sum_le_sum fun a _ =>
          h_anti hzero (lower_mem a) (lower_mem a).1
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hBreal : (B.card : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ (k - 1) := by exact_mod_cast hcB
  have hmul := mul_le_mul_of_nonneg_right hBreal (h_nonneg 0 hzero)
  have hdecomp : (∑ a ∈ I, h (lower a)) + ∑ a ∈ B, h (lower a) =
      ∑ a : Fin k → Fin N, h (lower a) := Finset.sum_sdiff (Finset.subset_univ B)
  calc
    _ ≤ (B.card : ℝ) * h 0 := by linarith only [hI, hB, hdecomp]
    _ ≤ _ := by simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

private theorem grid_gap_normalized {k N : ℕ} (hN : 0 < N) (h : (Fin k → ℝ) → ℝ)
    (h_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ h x) (h_anti : AntitoneOn h (Set.Icc 0 1)) :
    ((∑ a : Fin k → Fin N, h (lower a)) / (N : ℝ) ^ k) -
      ((∑ a : Fin k → Fin N, h (upper a)) / (N : ℝ) ^ k) ≤
      (k : ℝ) * h 0 / (N : ℝ) := by
  have hR : (0 : ℝ) < N := by exact_mod_cast hN
  have hg := grid_gap hN h h_nonneg h_anti
  rw [← sub_div]
  apply (div_le_iff₀ (pow_pos hR k)).mpr
  refine hg.trans_eq ?_
  cases k with
  | zero => simp
  | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp

-- Read each block of bits as a binary integer and reindex the average by the grid.
private def digit (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  match m with
  | 0 => Equiv.ofUnique (Fin 0 → Bool) (Fin 1)
  | m + 1 =>
      (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm.trans
        ((finTwoEquiv.symm.prodCongr (digit m)).trans
          ((finProdFinEquiv : Fin 2 × Fin (2 ^ m) ≃ Fin (2 * 2 ^ m)).trans
            (finCongr (by rw [pow_succ, Nat.mul_comm]))))

private theorem digit_mono (m : ℕ) : Monotone (digit m) := by
  induction m with
  | zero =>
      intro x y _
      have ex := (digit 0 x).isLt
      have ey := (digit 0 y).isLt
      change (digit 0 x).val ≤ (digit 0 y).val
      omega
  | succ m ih =>
      intro x y hxy
      have hhead : (finTwoEquiv.symm (x 0)).val ≤ (finTwoEquiv.symm (y 0)).val := by
        have h := hxy 0
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all [finTwoEquiv]
        exact (show ¬ ((true : Bool) ≤ false) by decide) h
      have htail : (digit m (Fin.tail x)).val ≤ (digit m (Fin.tail y)).val :=
        ih (fun i => hxy i.succ)
      change (digit m (Fin.tail x)).val + 2 ^ m * (finTwoEquiv.symm (x 0)).val ≤
        (digit m (Fin.tail y)).val + 2 ^ m * (finTwoEquiv.symm (y 0)).val
      exact Nat.add_le_add htail (Nat.mul_le_mul_left _ hhead)

private def gridIndex (k m : ℕ) : (Fin (k * m) → Bool) ≃ (Fin k → Fin (2 ^ m)) :=
  ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.curry (Fin k) (Fin m) Bool)).trans (Equiv.piCongrRight fun _ => digit m)

private theorem gridIndex_mono (k m : ℕ) : Monotone (gridIndex k m) := by
  intro x y hxy i
  apply digit_mono
  intro j
  exact hxy (finProdFinEquiv (i, j))

private noncomputable def sample (k m : ℕ) (b : Fin (k * m) → Bool) (i : Fin k) : ℝ :=
  lower (gridIndex k m b) i

private theorem sample_mono (k m : ℕ) : Monotone (sample k m) := by
  intro x y hxy i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (gridIndex_mono k m hxy i)) (by positivity)

private theorem sample_mem (k m : ℕ) (b : Fin (k * m) → Bool) :
    sample k m b ∈ Set.Icc 0 1 :=
  lower_mem (gridIndex k m b)

private theorem sample_average (k m : ℕ) (h : (Fin k → ℝ) → ℝ) :
    (∑ b, h (sample k m b)) / (2 : ℝ) ^ (k * m) =
      (∑ a : Fin k → Fin (2 ^ m), h (lower a)) /
        (((2 ^ m : ℕ) : ℝ) ^ k) := by
  have hsum := (gridIndex k m).sum_comp
    (fun a : Fin k → Fin (2 ^ m) => h (lower a))
  change (∑ b, h (sample k m b)) = _ at hsum
  rw [hsum, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm m k]

private theorem sample_tendsto (k : ℕ) (h : (Fin k → ℝ) → ℝ) (I C : ℝ)
    (bounds : ∀ N : ℕ, 0 < N →
      let L := (∑ a : Fin k → Fin N, h (lower a)) / ((N : ℝ) ^ k)
      I ≤ L ∧ L ≤ I + C / N) :
    Tendsto (fun m ↦ (∑ b, h (sample k m b)) / (2 : ℝ) ^ (k * m)) atTop (𝓝 I) := by
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hupper : Tendsto (fun m : ℕ => I + C / (2 : ℝ) ^ m) atTop (𝓝 I) := by
    simpa using (tendsto_const_nhds (x := I)).add
      ((tendsto_const_nhds (x := C)).div_atTop hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro m
    dsimp only
    rw [sample_average]
    exact (bounds (2 ^ m) (by positivity)).1
  · intro m
    dsimp only
    rw [sample_average]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (bounds (2 ^ m) (by positivity)).2

private theorem approximation : OMA.R_arxiv_2107_09838_R1.H2 := by
  intro k
  refine ⟨fun m => k * m, sample k, sample_mono k, sample_mem k, ?_⟩
  intro h hmeas hnonneg hanti
  apply sample_tendsto k h (OMA.S_arxiv_2107_09838.expect h) ((k : ℝ) * h 0)
  intro N hN
  have hs := integral_sandwich hN hmeas hnonneg hanti
  have hg := grid_gap_normalized hN h hnonneg hanti
  dsimp only [OMA.S_arxiv_2107_09838.expect]
  exact ⟨hs.2, by linarith only [hs.1, hg]⟩

end FKGGridApproximation

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1.H2 := FKGGridApproximation.approximation
