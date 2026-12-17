import OMAStatements.S_mo_478956

open MeasureTheory Filter Set
open scoped ENNReal

namespace OMA.S_mo_478956

private def Controlled {X : Type*} [TopologicalSpace X]
    (S : SectionValues X) (d : ℕ) (B : ℝ) : Prop :=
  ∀ x, ∃ s : S.Section d, 0 < S.value s x ∧
    ∀ y, S.value s y ≤ B * S.value s x

private theorem controlled_of_generated {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : SectionValues X) (d : ℕ) (h : ∀ x, ∃ s : S.Section d, 0 < S.value s x) :
    ∃ B : ℝ, 1 ≤ B ∧ Controlled S d B := by
  classical
  choose s hs using h
  have hb (x : X) : ∃ A : ℝ, ∀ y, S.value (s x) y ≤ A := by
    obtain ⟨A, hA⟩ := isCompact_univ.bddAbove_image (S.continuous (s x)).continuousOn
    exact ⟨A, fun y => hA ⟨y, mem_univ y, rfl⟩⟩
  choose A hA using hb
  let U (x : X) := {y | S.value (s x) x / 2 < S.value (s x) y}
  have ho (x : X) : IsOpen (U x) := isOpen_lt continuous_const (S.continuous (s x))
  have hc : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by change S.value (s x) x / 2 < S.value (s x) x; linarith [hs x]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let b (x : X) := max 0 (A x / (S.value (s x) x / 2))
  let B := 1 + ∑ z ∈ t, b z
  have hb0 (x : X) : 0 ≤ b x := le_max_left _ _
  have hB : 1 ≤ B := by
    simpa [B] using Finset.sum_nonneg (fun x _ => hb0 x)
  refine ⟨B, hB, fun x => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hzt, hzx⟩ := mem_iUnion.mp hz
  change S.value (s z) z / 2 < S.value (s z) x at hzx
  have hp : 0 < S.value (s z) z / 2 := half_pos (hs z)
  have hbB : b z ≤ B :=
    (Finset.single_le_sum (fun x _ => hb0 x) hzt).trans (by dsimp [B]; linarith)
  refine ⟨s z, hp.trans hzx, fun y => (hA z y).trans ?_⟩
  calc
    A z ≤ b z * (S.value (s z) z / 2) := (div_le_iff₀ hp).mp (le_max_right _ _)
    _ ≤ b z * S.value (s z) x := mul_le_mul_of_nonneg_left hzx.le (hb0 z)
    _ ≤ B * S.value (s z) x := mul_le_mul_of_nonneg_right hbB (S.nonneg _ _)

private theorem measurable_cost {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : SectionValues X) (μ : Measure X) (d : ℕ)
    (h : ∀ x, ∃ s : S.Section d, 0 < S.value s x) :
    Measurable (cost S μ d) := by
  apply UpperSemicontinuous.measurable
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  let U (s : S.Section d) := {x | 0 < S.value s x ∧ l2 S μ s < a * S.value s x}
  have heq : (cost S μ d) ⁻¹' Iio a = ⋃ s, U s := by
    ext x
    have hb : BddBelow {r : ℝ | ∃ s : S.Section d, 0 < S.value s x ∧
        r = l2 S μ s / S.value s x} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) hs.le
    obtain ⟨s, hs⟩ := h x
    have hn : {r : ℝ | ∃ s : S.Section d, 0 < S.value s x ∧
        r = l2 S μ s / S.value s x}.Nonempty := ⟨_, s, hs, rfl⟩
    change sInf _ < a ↔ x ∈ ⋃ s, U s
    rw [csInf_lt_iff hb hn, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, ht'⟩
      exact ⟨t, ht, (div_lt_iff₀ ht).mp ht'⟩
    · rintro ⟨t, ht, ht'⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (div_lt_iff₀ ht).mpr ht'⟩
  rw [heq]
  exact isOpen_iUnion fun s => (isOpen_lt continuous_const (S.continuous s)).inter
    (isOpen_lt continuous_const (continuous_const.mul (S.continuous s)))

private theorem controlled_mul {X : Type*} [TopologicalSpace X] (S : SectionValues X)
    {d e : ℕ} {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ht : Controlled S d B) (hu : Controlled S e D) :
    Controlled S (d + e) (B * D) := by
  intro x
  obtain ⟨s, hs, hsy⟩ := ht x
  obtain ⟨t, ht, hty⟩ := hu x
  refine ⟨S.mul s t, by rw [S.value_mul]; exact mul_pos hs ht, fun y => ?_⟩
  rw [S.value_mul, S.value_mul]
  calc
    _ ≤ (B * S.value s x) * (D * S.value t x) :=
      mul_le_mul (hsy y) (hty y) (S.nonneg _ _) (mul_nonneg hb hs.le)
    _ = _ := by ring

private theorem controlled_pow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : SectionValues X) : ∃ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ d ≥ m, Controlled S d (B ^ d) := by
  classical
  obtain ⟨n, hn⟩ := S.generated
  let m := n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have aux (d : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ (m ≤ d → Controlled S d B) := by
    by_cases hd : m ≤ d
    · obtain ⟨B, hB, h⟩ := controlled_of_generated S d (hn d (by dsimp [m] at hd; omega))
      exact ⟨B, hB, fun _ => h⟩
    · exact ⟨1, le_rfl, fun h => (hd h).elim⟩
  choose b hb h using aux
  let B := 1 + ∑ d ∈ Finset.range (m + m), b d
  have hb0 (d : ℕ) : 0 ≤ b d := zero_le_one.trans (hb d)
  have hB : 1 ≤ B := by
    simpa [B] using Finset.sum_nonneg (fun d _ => hb0 d)
  have small (d : ℕ) (hd : m ≤ d) (hd' : d < m + m) : Controlled S d (B ^ d) := by
    have hbB : b d ≤ B :=
      (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_range.mpr hd')).trans (by
        dsimp [B]; linarith)
    have hBd : B ≤ B ^ d := by
      calc
        B = B ^ (1 : ℕ) := (pow_one B).symm
        _ ≤ B ^ d := pow_le_pow_right₀ hB (by omega)
    intro x
    obtain ⟨s, hs, hsy⟩ := h d hd x
    exact ⟨s, hs, fun y => (hsy y).trans (mul_le_mul_of_nonneg_right (hbB.trans hBd) hs.le)⟩
  refine ⟨m, B, hB, fun d => ?_⟩
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hd' : d < m + m
    · exact small d hd hd'
    · have hsub : Controlled S (d - m) (B ^ (d - m)) := ih (d - m) (by omega) (by omega)
      have hbase := small m le_rfl (by omega)
      have result := controlled_mul S (pow_nonneg (zero_le_one.trans hB) _)
        (pow_nonneg (zero_le_one.trans hB) _) hbase hsub
      rwa [← pow_add, show m + (d - m) = d by omega] at result

end OMA.S_mo_478956

open OMA.S_mo_478956

theorem OMA.solution : type_of% @OMA.S_mo_478956.main := by
  intro X _ _ _ _ S
  classical
  obtain ⟨m, B, hB, h⟩ := controlled_pow S
  refine ⟨Real.log B + 1, by linarith [Real.log_nonneg hB], fun μ _ => ?_⟩
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (max m 1)] with d hd
  have hd1 : 1 ≤ d := (le_max_right m 1).trans hd
  have hBd : 0 < B ^ d := pow_pos (zero_lt_one.trans_le hB) _
  have hcost (x : X) : 0 ≤ cost S μ d x ∧ cost S μ d x ≤ B ^ d := by
    obtain ⟨s, hs, hsy⟩ := h d ((le_max_left m 1).trans hd) x
    let R := B ^ d * S.value s x
    have hR : 0 ≤ R := mul_nonneg hBd.le hs.le
    have hi : (∫⁻ y, ENNReal.ofReal (S.value s y ^ 2) ∂μ) ≤ ENNReal.ofReal (R ^ 2) := by
      calc
        _ ≤ ∫⁻ _ : X, ENNReal.ofReal (R ^ 2) ∂μ := lintegral_mono fun y =>
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (S.nonneg s y) (hsy y) _)
        _ = _ := by simp
    have hl2 : l2 S μ s ≤ R := by
      unfold l2
      calc
        _ ≤ Real.sqrt (R ^ 2) := (Real.sqrt_le_sqrt
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
            (ENNReal.toReal_ofReal (sq_nonneg R))))
        _ = R := Real.sqrt_sq hR
    have hmem : l2 S μ s / S.value s x ∈
        {r : ℝ | ∃ s : S.Section d, 0 < S.value s x ∧ r = l2 S μ s / S.value s x} :=
      ⟨s, hs, rfl⟩
    have hlow : ∀ r ∈ {r : ℝ | ∃ s : S.Section d, 0 < S.value s x ∧
        r = l2 S μ s / S.value s x}, 0 ≤ r := by
      rintro r ⟨s, hs, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) hs.le
    exact ⟨le_csInf ⟨_, hmem⟩ hlow,
      (csInf_le ⟨0, hlow⟩ hmem).trans ((div_le_iff₀ hs).mpr hl2)⟩
  have hmCost : Measurable (cost S μ d) :=
    measurable_cost S μ d fun x => by
      obtain ⟨s, hs, _⟩ := h d ((le_max_left m 1).trans hd) x
      exact ⟨s, hs⟩
  have hInteg : Integrable (cost S μ d) μ :=
    Integrable.mono_nonneg (integrable_const (B ^ d)) hmCost.aestronglyMeasurable
      (ae_of_all _ fun x => (hcost x).1) (ae_of_all _ fun x => (hcost x).2)
  have ha0 : 0 ≤ average S μ d := integral_nonneg fun x => (hcost x).1
  have ha : average S μ d ≤ B ^ d := by
    calc
      _ ≤ ∫ _ : X, B ^ d ∂μ :=
        integral_mono hInteg (integrable_const _) fun x => (hcost x).2
      _ = _ := by simp
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  by_cases ha' : average S μ d = 0
  · rw [ha', ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hdp) (EReal.coe_ne_top _)]
    exact bot_le
  · have hpositive := lt_of_le_of_ne ha0 (Ne.symm ha')
    rw [ENNReal.log_ofReal_of_pos hpositive, ← EReal.coe_div, EReal.coe_le_coe_iff]
    have hlog := Real.log_le_log hpositive ha
    rw [Real.log_pow] at hlog
    apply (div_le_iff₀ hdp).mpr
    nlinarith

