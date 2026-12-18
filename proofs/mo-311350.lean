import OMAStatements.S_mo_311350
import Mathlib

namespace OMA.S_mo_311350

open MeasureTheory Set
open scoped ENNReal

private def entryBox (ι : Type*) (lo hi : ℝ) : Set (ι → ℝ) :=
  Icc (fun _ => lo) (fun _ => hi)

private lemma volume_entryBox {ι : Type*} [Fintype ι] (lo hi : ℝ) :
    volume (entryBox ι lo hi) = ENNReal.ofReal (hi - lo) ^ Fintype.card ι := by
  simp [entryBox, Real.volume_Icc_pi]

private lemma compact_entryBox {ι : Type*} [Fintype ι] (lo hi : ℝ) :
    IsCompact (entryBox ι lo hi) := by
  rw [entryBox, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma measurable_entryBox {ι : Type*} [Fintype ι] (lo hi : ℝ) :
    MeasurableSet (entryBox ι lo hi) :=
  (compact_entryBox lo hi).isClosed.measurableSet

private lemma volume_le_of_sections {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {s : Set (α × β)} {t : Set β} {c : ℝ≥0∞}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsupport : ∀ x y, (x, y) ∈ s → y ∈ t)
    (hsection : ∀ y ∈ t, volume ((fun x => (x, y)) ⁻¹' s) ≤ c) :
    volume s ≤ c * volume t := by
  change (volume.prod volume) s ≤ _
  rw [Measure.prod_apply_symm hs, ← lintegral_indicator_const ht]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ t
  · simpa [hy] using hsection y hy
  · have hempty : (fun x => (x, y)) ⁻¹' s = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx => hy (hsupport x y hx)
    simp [hy, hempty]

private lemma normalize {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ x i / x i = 1 ∧ ∀ j, |x j / x i| ≤ 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |x j|) ⟨j, Finset.mem_univ j⟩
  have habs : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ j))
  have hxi : x i ≠ 0 := abs_pos.mp habs
  refine ⟨i, hxi, div_self hxi, fun k => ?_⟩
  rw [abs_div, div_le_iff₀ habs, one_mul]
  exact hi k (Finset.mem_univ k)

private lemma sum_mul_sq_le_card {ι : Type*} [Fintype ι] (f x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    (∑ i, f i * x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
  have hxsum : (∑ i, x i ^ 2) ≤ (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).2 (hx i)
      _ = _ := by simp
  calc
    _ ≤ (∑ i, f i ^ 2) * (∑ i, x i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ i, f i ^ 2) * (Fintype.card ι : ℝ) :=
      mul_le_mul_of_nonneg_left hxsum (Finset.sum_nonneg fun i _ => sq_nonneg (f i))
    _ = _ := mul_comm _ _

private def asMatrix {n : ℕ} (A : Entries n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A (i, j)

private def residual {n : ℕ} (A : Entries n) (x : Fin n → ℝ) : ℝ :=
  ∑ r, (∑ j, A (r, j) * x j) ^ 2

private def columnCover {n : ℕ} (i : Fin n) (lo hi ε : ℝ) : Set (Entries n) :=
  {A ∈ box n lo hi | ∃ x : Fin n → ℝ,
    x ∈ entryBox (Fin n) (-1) 1 ∧ x i = 1 ∧ residual A x ≤ (n : ℝ) * ε ^ 2}

private lemma compact_columnCover {n : ℕ} (i : Fin n) (lo hi ε : ℝ) :
    IsCompact (columnCover i lo hi ε) := by
  let s : Set (Entries n × (Fin n → ℝ)) := box n lo hi ×ˢ entryBox (Fin n) (-1) 1
  let t : Set (Entries n × (Fin n → ℝ)) :=
    {p | p.2 i = 1} ∩ {p | residual p.1 p.2 ≤ (n : ℝ) * ε ^ 2}
  have hs : IsCompact s := (compact_entryBox lo hi).prod (compact_entryBox (-1) 1)
  have hEval : Continuous (fun p : Entries n × (Fin n → ℝ) => p.2 i) := by fun_prop
  have hr : Continuous (fun p : Entries n × (Fin n → ℝ) => residual p.1 p.2) := by
    unfold residual
    fun_prop
  have ht : IsClosed t :=
    (isClosed_eq hEval continuous_const).inter (isClosed_le hr continuous_const)
  have himage : Prod.fst '' (s ∩ t) = columnCover i lo hi ε := by
    ext A
    constructor
    · rintro ⟨⟨A', x⟩, ⟨⟨hA', hx⟩, ⟨hxi, hrx⟩⟩, rfl⟩
      exact ⟨hA', x, hx, hxi, hrx⟩
    · rintro ⟨hA, x, hx, hxi, hrx⟩
      exact ⟨(A, x), ⟨⟨hA, hx⟩, ⟨hxi, hrx⟩⟩, rfl⟩
  rw [← himage]
  exact (hs.inter_right ht).image continuous_fst

private lemma tube_mem_cover {n : ℕ} {A : Entries n} {lo hi ε : ℝ}
    (hA : A ∈ tube n ε) (hbox : A ∈ box n lo hi) :
    A ∈ ⋃ i, columnCover i lo hi ε := by
  obtain ⟨B, -, hB, hdist⟩ := hA
  change (asMatrix B).det = 0 at hB
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  obtain ⟨i, -, hxi, hxabs⟩ := normalize v hv
  let x : Fin n → ℝ := fun j => v j / v i
  have hBx (r : Fin n) : (∑ j, B (r, j) * x j) = 0 := by
    have hrow : (∑ j, B (r, j) * v j) = 0 := congrFun hBv r
    simp only [x, ← mul_div_assoc, ← Finset.sum_div, hrow, zero_div]
  have hdiff (r : Fin n) :
      (∑ j, A (r, j) * x j) = ∑ j, (A (r, j) - B (r, j)) * x j := by
    simp only [sub_mul, Finset.sum_sub_distrib, hBx, sub_zero]
  have hsq : (∑ p : Fin n × Fin n, (A p - B p) ^ 2) ≤ ε ^ 2 := by
    exact (Real.sqrt_le_iff.mp hdist.le).2
  apply mem_iUnion.mpr
  refine ⟨i, hbox, x, ⟨fun j => (abs_le.mp (hxabs j)).1,
    fun j => (abs_le.mp (hxabs j)).2⟩, hxi, ?_⟩
  unfold residual
  calc
    _ ≤ ∑ r : Fin n, (n : ℝ) * ∑ j : Fin n, (A (r, j) - B (r, j)) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      rw [hdiff r]
      simpa using sum_mul_sq_le_card (fun j => A (r, j) - B (r, j)) x hxabs
    _ = (n : ℝ) * ∑ p : Fin n × Fin n, (A p - B p) ^ 2 := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)

private lemma tube_subset_box (n : ℕ) (ε : ℝ) :
    tube n ε ⊆ box n (-ε) (1 + ε) := by
  rintro A ⟨B, ⟨hl, hh⟩, -, hdist⟩
  have hε := (Real.sqrt_nonneg _).trans hdist.le
  have hsq := (Real.sqrt_le_iff.mp hdist.le).2
  have hd (p : Fin n × Fin n) : |A p - B p| ≤ ε := by
    apply abs_le_of_sq_le_sq _ hε
    exact (Finset.single_le_sum (f := fun q => (A q - B q) ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)).trans hsq
  exact ⟨fun p => by linarith [(abs_le.mp (hd p)).1, hl p],
    fun p => by linarith [(abs_le.mp (hd p)).2, hh p]⟩

private lemma slab_volume {m : ℕ} (w : Fin (m + 1) → ℝ) (r : Fin (m + 1))
    (hw : w r = 1) (lo hi b : ℝ) :
    volume (entryBox (Fin (m + 1)) lo hi ∩ {y | |∑ j, w j * y j| ≤ b}) ≤
      ENNReal.ofReal (2 * b) * ENNReal.ofReal (hi - lo) ^ m := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r).symm
  let s := entryBox (Fin (m + 1)) lo hi ∩ {y | |∑ j, w j * y j| ≤ b}
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r).symm _
  have hfun : Continuous (fun y : Fin (m + 1) → ℝ => |∑ j, w j * y j|) := by fun_prop
  have hs : MeasurableSet s :=
    (measurable_entryBox lo hi).inter (isClosed_le hfun continuous_const).measurableSet
  change volume s ≤ _
  rw [← he.measure_preimage_equiv s]
  have hbox : volume (entryBox (Fin m) lo hi) = ENNReal.ofReal (hi - lo) ^ m := by
    simp [volume_entryBox]
  rw [← hbox]
  apply volume_le_of_sections (e.measurable hs) (measurable_entryBox lo hi)
  · intro a z haz
    have hb : e (a, z) ∈ entryBox (Fin (m + 1)) lo hi := haz.1
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa [e] using hb.1 (r.succAbove j)
    · simpa [e] using hb.2 (r.succAbove j)
  · intro z _
    let c := ∑ j : Fin m, w (r.succAbove j) * z j
    have hsub : (fun a : ℝ => (a, z)) ⁻¹' (e ⁻¹' s) ⊆ Icc (-b - c) (b - c) := by
      intro a ha
      have habs : |∑ j, w j * e (a, z) j| ≤ b := ha.2
      have heval : (∑ j, w j * e (a, z) j) = a + c := by
        rw [Fin.sum_univ_succAbove _ r]
        simp [e, hw, c]
      rw [heval, abs_le] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    calc
      _ ≤ volume (Icc (-b - c) (b - c)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * b) := by
        rw [Real.volume_Icc]
        congr 1
        ring

private abbrev OtherEntries {n : ℕ} (i : Fin n) :=
  {p : Fin n × Fin n // p.2 ≠ i}

private def columnIndexEquiv {n : ℕ} (i : Fin n) :
    (Fin n ⊕ OtherEntries i) ≃ Fin n × Fin n where
  toFun := Sum.elim (fun r => (r, i)) Subtype.val
  invFun p := if h : p.2 = i then Sum.inl p.1 else Sum.inr ⟨p, h⟩
  left_inv := by
    rintro (r | p)
    · simp
    · simp [p.property]
  right_inv := by
    intro p
    dsimp only
    split
    · rename_i h
      exact Prod.ext rfl h.symm
    · rfl

private def assemble {n : ℕ} (i : Fin n) :
    ((Fin n → ℝ) × (OtherEntries i → ℝ)) ≃ᵐ Entries n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (columnIndexEquiv i))

private lemma assemble_preserves_volume {n : ℕ} (i : Fin n) :
    MeasurePreserving (assemble i) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (columnIndexEquiv i)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))

private lemma assemble_at_column {n : ℕ} (i r : Fin n) (y : Fin n → ℝ)
    (z : OtherEntries i → ℝ) : assemble i (y, z) (r, i) = y r := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (columnIndexEquiv i)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm (y, z))
    ((columnIndexEquiv i) (Sum.inl r)) = y r
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma assemble_at_other {n : ℕ} (i r j : Fin n) (hj : j ≠ i) (y : Fin n → ℝ)
    (z : OtherEntries i → ℝ) : assemble i (y, z) (r, j) = z ⟨(r, j), hj⟩ := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (columnIndexEquiv i)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm (y, z))
    ((columnIndexEquiv i) (Sum.inr ⟨(r, j), hj⟩)) = z ⟨(r, j), hj⟩
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

-- With the other columns fixed, one normalized left null vector gives
-- a slab containing the whole section, independently of the right null witness.
private lemma column_section_in_slab {n : ℕ} (i : Fin n) (z : OtherEntries i → ℝ)
    (lo hi ε : ℝ) (hε : 0 ≤ ε) :
    ∃ w : Fin n → ℝ, ∃ r : Fin n, w r = 1 ∧
      ∀ y : Fin n → ℝ, assemble i (y, z) ∈ columnCover i lo hi ε →
        |∑ j, w j * y j| ≤ (n : ℝ) * ε := by
  let C := assemble i (0, z)
  have hdet : (asMatrix C).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro r
    exact assemble_at_column i r 0 z
  obtain ⟨v, hv, hvC⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨r, -, hwr, hwabs⟩ := normalize v hv
  let w : Fin n → ℝ := fun j => v j / v r
  have hwC (j : Fin n) : (∑ t, w t * C (t, j)) = 0 := by
    have hcol : (∑ t, v t * C (t, j)) = 0 := congrFun hvC j
    simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, hcol, zero_div]
  refine ⟨w, r, hwr, fun y hy => ?_⟩
  obtain ⟨-, x, -, hxi, hres⟩ := hy
  let A := assemble i (y, z)
  have hoff (j : Fin n) (hj : j ≠ i) : (∑ t, w t * A (t, j)) = 0 := by
    rw [← hwC j]
    apply Finset.sum_congr rfl
    intro t _
    simp only [A, C, assemble_at_other i t j hj]
  have hsum :
      (∑ t, (∑ j, A (t, j) * x j) * w t) = ∑ j, (∑ t, w t * A (t, j)) * x j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hdot : (∑ t, (∑ j, A (t, j) * x j) * w t) = ∑ t, w t * y t := by
    rw [hsum, Finset.sum_eq_single i]
    · simp [hxi, A, assemble_at_column]
    · intro j _ hj
      rw [hoff j hj, zero_mul]
    · simp
  have hcs := sum_mul_sq_le_card (fun t => ∑ j, A (t, j) * x j) w hwabs
  rw [hdot, Fintype.card_fin] at hcs
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg n) hε)
  calc
    _ ≤ (n : ℝ) * residual A x := hcs
    _ ≤ (n : ℝ) * ((n : ℝ) * ε ^ 2) :=
      mul_le_mul_of_nonneg_left hres (Nat.cast_nonneg n)
    _ = ((n : ℝ) * ε) ^ 2 := by ring

private lemma volume_columnCover {m : ℕ} (i : Fin (m + 1)) (lo hi ε : ℝ) (hε : 0 ≤ ε) :
    volume (columnCover i lo hi ε) ≤
      ENNReal.ofReal (2 * ((m + 1 : ℕ) : ℝ) * ε) *
        ENNReal.ofReal (hi - lo) ^ ((m + 1) * (m + 1) - 1) := by
  let e := assemble i
  let s := e ⁻¹' columnCover i lo hi ε
  let t := entryBox (OtherEntries i) lo hi
  let d := ENNReal.ofReal (hi - lo)
  have hs : MeasurableSet s := e.measurable (compact_columnCover i lo hi ε).isClosed.measurableSet
  have ht : MeasurableSet t := measurable_entryBox lo hi
  have hvol : volume s ≤ (ENNReal.ofReal (2 * (((m + 1 : ℕ) : ℝ) * ε)) * d ^ m) * volume t := by
    apply volume_le_of_sections hs ht
    · intro y z hy
      have hbox := hy.1
      refine ⟨fun ⟨⟨r, j⟩, hj⟩ => ?_, fun ⟨⟨r, j⟩, hj⟩ => ?_⟩
      · simpa [e, assemble_at_other i r j hj] using hbox.1 (r, j)
      · simpa [e, assemble_at_other i r j hj] using hbox.2 (r, j)
    · intro z _
      obtain ⟨w, r, hwr, hw⟩ := column_section_in_slab i z lo hi ε hε
      have hsub : (fun y : Fin (m + 1) → ℝ => (y, z)) ⁻¹' s ⊆
          entryBox (Fin (m + 1)) lo hi ∩
            {y | |∑ j, w j * y j| ≤ ((m + 1 : ℕ) : ℝ) * ε} := by
        intro y hy
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, hw y hy⟩
        · simpa [e, assemble_at_column] using hy.1.1 (j, i)
        · simpa [e, assemble_at_column] using hy.1.2 (j, i)
      exact (measure_mono hsub).trans (slab_volume w r hwr lo hi _)
  have hcard : m + 1 + Fintype.card (OtherEntries i) = (m + 1) * (m + 1) := by
    simpa using Fintype.card_congr (columnIndexEquiv i)
  have hexp : m + Fintype.card (OtherEntries i) = (m + 1) * (m + 1) - 1 := by omega
  have hvolume_t : volume t = d ^ Fintype.card (OtherEntries i) := volume_entryBox lo hi
  have hvolume_s : volume s = volume (columnCover i lo hi ε) :=
    (assemble_preserves_volume i).measure_preimage_equiv _
  rw [hvolume_s, hvolume_t, mul_assoc, ← pow_add, hexp] at hvol
  simpa only [mul_assoc] using hvol

private lemma bound_in_box (m : ℕ) (lo hi ε : ℝ) (hε : 0 ≤ ε) (hbox : lo ≤ hi) :
    volume (tube (m + 1) ε ∩ box (m + 1) lo hi) ≤
      ENNReal.ofReal (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ε * (hi - lo) ^ ((m + 1) * (m + 1) - 1)) := by
  let n := m + 1
  let c := ENNReal.ofReal (2 * (n : ℝ) * ε) * ENNReal.ofReal (hi - lo) ^ (n * n - 1)
  have hvol : volume (tube n ε ∩ box n lo hi) ≤ (n : ℝ≥0∞) * c := calc
    _ ≤ volume (⋃ i : Fin n, columnCover i lo hi ε) :=
      measure_mono fun _ hA => tube_mem_cover hA.1 hA.2
    _ ≤ ∑ i : Fin n, volume (columnCover i lo hi ε) := by
      simpa only [tsum_fintype] using measure_iUnion_le (fun i : Fin n => columnCover i lo hi ε)
    _ ≤ ∑ _i : Fin n, c :=
      Finset.sum_le_sum fun i _ => volume_columnCover i lo hi ε hε
    _ = _ := by simp [nsmul_eq_mul]
  have hc : (n : ℝ≥0∞) * c =
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 * ε * (hi - lo) ^ (n * n - 1)) := by
    unfold c
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (sub_nonneg.mpr hbox),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (n : ℝ) * ε),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  exact hvol.trans_eq hc

private theorem main_proof (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    volume (tube n ε) ≤
      ENNReal.ofReal (2 * (n : ℝ)^2 * ε * (1 + 2 * ε) ^ (n * n - 1)) ∧
    volume (tube n ε ∩ box n 0 1) ≤ ENNReal.ofReal (2 * (n : ℝ)^2 * ε) := by
  cases n with
  | zero =>
    have h : tube 0 ε = ∅ := by
      ext A
      simp [tube, Matrix.det_isEmpty]
    simp [h]
  | succ m =>
    refine ⟨?_, ?_⟩
    · have h := bound_in_box m (-ε) (1 + ε) ε hε (by linarith)
      rwa [Set.inter_eq_left.mpr (tube_subset_box (m + 1) ε),
        show 1 + ε - (-ε) = 1 + 2 * ε by ring] at h
    · simpa using bound_in_box m 0 1 ε hε zero_le_one

end OMA.S_mo_311350

theorem OMA.solution : type_of% @OMA.S_mo_311350.main := OMA.S_mo_311350.main_proof
