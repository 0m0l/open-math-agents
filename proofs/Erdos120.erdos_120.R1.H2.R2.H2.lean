import OMAReductions.R_Erdos120_erdos_120_R1_H2_R2
import Mathlib

/-! Put `X = c • A`. From `X` we extract a base point `b` and offsets `e 0, …, e (2m)`, with every
`b + e k ∈ X` and each `|e (k+1)|` at least `8m` times `|e k|`: either `X` is bounded and `b` is an
accumulation point, or `X` is unbounded and `b = 0`. Nested intervals then give a frequency `u`
such that `fract (e k * u)` lies in the `k`-th cell of length `1/(2m)` for each `k < 2m`.
For such `u`, every translate of the points `b + e k` meets each of the `m` periodic classes
`Q i = {x | ⌊m * fract (x * u)⌋ = i}`. These classes are disjoint, so some `E ∩ Q i` has measure at
most `ε` once `volume E < m * ε`. Deleting `U = E ∩ Q i` therefore kills every translate of `X`. -/

namespace Erdos120Avoid

open MeasureTheory

/-- One nested-interval step: inside an interval of length `2/|e|` there is a subinterval of
length `1/(2M|e|)` on which `fract (e * u)` stays in the `k`-th cell of length `1/M`. -/
theorem step (e α : ℝ) (he : e ≠ 0) (M k : ℕ) (hM : 0 < M) (hk : k < M) :
    ∃ α', α ≤ α' ∧ α' + 1 / (2 * M * |e|) ≤ α + 2 / |e| ∧
      ∀ u, α' ≤ u → u ≤ α' + 1 / (2 * M * |e|) →
        (k : ℝ) ≤ M * Int.fract (e * u) ∧ (M : ℝ) * Int.fract (e * u) < k + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := hM'.ne'
  have hkM : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) / M with hc_def
  set w : ℝ := 1 / (2 * M) with hw_def
  have hMc : (M : ℝ) * c = k := by rw [hc_def]; field_simp
  have hMw : (M : ℝ) * w = 1 / 2 := by rw [hw_def]; field_simp
  have hc0 : 0 ≤ c := by rw [hc_def]; exact div_nonneg (Nat.cast_nonneg k) hM'.le
  have hw0 : 0 < w := by rw [hw_def]; exact div_pos one_pos (by linarith)
  have hcw : c + w < 1 := by
    have h1 : (M : ℝ) * (c + w) < M * 1 := by rw [mul_add, hMc, hMw]; linarith
    exact lt_of_mul_lt_mul_left h1 hM'.le
  have hw1 : w ≤ 1 := by linarith
  have key : ∀ u : ℝ, ∀ n : ℤ, (n : ℝ) + c ≤ e * u → e * u ≤ n + c + w →
      (k : ℝ) ≤ M * Int.fract (e * u) ∧ (M : ℝ) * Int.fract (e * u) < k + 1 := by
    intro u n h1 h2
    have hf : Int.fract (e * u) = e * u - n := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, n, by ring⟩
    rw [hf]
    have a1 : (M : ℝ) * c ≤ M * (e * u - n) := mul_le_mul_of_nonneg_left (by linarith) hM'.le
    have a2 : (M : ℝ) * (e * u - n) ≤ M * (c + w) := mul_le_mul_of_nonneg_left (by linarith) hM'.le
    rw [mul_add, hMc, hMw] at a2
    rw [hMc] at a1
    constructor <;> linarith
  rcases lt_or_gt_of_ne he with hneg | hpos
  · -- negative frequency
    have hae : |e| = -e := abs_of_neg hneg
    have heL : e * (1 / (2 * M * |e|)) = -w := by
      rw [hae, hw_def]; field_simp
      try ring
    have he2 : e * (2 / |e|) = -2 := by
      rw [hae]; field_simp
      try ring
    set n : ℤ := ⌊e * α - c - w⌋ with hn
    have hn1 : (n : ℝ) ≤ e * α - c - w := Int.floor_le _
    have hn2 : e * α - c - w < n + 1 := Int.lt_floor_add_one _
    set α' : ℝ := (n + c + w) / e with hα'
    have heα' : e * α' = n + c + w := by rw [hα']; field_simp
    refine ⟨α', ?_, ?_, ?_⟩
    · rw [← mul_le_mul_left_of_neg hneg]; linarith
    · rw [← mul_le_mul_left_of_neg hneg, mul_add, mul_add, heL, he2, heα']; linarith
    · intro u hu1 hu2
      apply key u n
      · have := mul_le_mul_of_nonpos_left hu2 hneg.le
        rw [mul_add, heL, heα'] at this; linarith
      · have := mul_le_mul_of_nonpos_left hu1 hneg.le
        rw [heα'] at this; linarith
  · -- positive frequency
    have hae : |e| = e := abs_of_pos hpos
    have heL : e * (1 / (2 * M * |e|)) = w := by
      rw [hae, hw_def]; field_simp
      try ring
    have he2 : e * (2 / |e|) = 2 := by
      rw [hae]; field_simp
      try ring
    set n : ℤ := ⌈e * α - c⌉ with hn
    have hn1 : e * α - c ≤ n := Int.le_ceil _
    have hn2 : (n : ℝ) < e * α - c + 1 := Int.ceil_lt_add_one _
    set α' : ℝ := (n + c) / e with hα'
    have heα' : e * α' = n + c := by rw [hα']; field_simp
    refine ⟨α', ?_, ?_, ?_⟩
    · rw [← mul_le_mul_iff_of_pos_left hpos]; linarith
    · rw [← mul_le_mul_iff_of_pos_left hpos, mul_add, mul_add, heL, he2, heα']; linarith
    · intro u hu1 hu2
      apply key u n
      · have := mul_le_mul_of_nonneg_left hu1 hpos.le
        rw [heα'] at this; linarith
      · have := mul_le_mul_of_nonneg_left hu2 hpos.le
        rw [mul_add, heL, heα'] at this; linarith

/-- Nested intervals: one frequency puts every `fract (e k * u)`, `k < M`, in its own cell. -/
theorem nested (M : ℕ) (hM : 0 < M) (e : ℕ → ℝ) (he : ∀ j, j < M → e j ≠ 0)
    (hr : ∀ j, j < M → 4 * M * |e j| ≤ |e (j + 1)|) :
    ∀ n, n ≤ M → ∃ α : ℝ, ∀ u, α ≤ u → u ≤ α + 2 / |e n| →
      ∀ k, k < n → (k : ℝ) ≤ M * Int.fract (e k * u) ∧ (M : ℝ) * Int.fract (e k * u) < k + 1 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, fun u _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨α, hα⟩ := ih (by omega)
    obtain ⟨α', h1, h2, h3⟩ := step (e n) α (he n (by omega)) M n hM (by omega)
    have hpos : 0 < |e n| := abs_pos.mpr (he n (by omega))
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 : 0 < 4 * (M : ℝ) * |e n| := mul_pos (mul_pos (by norm_num) hM') hpos
    have h2M : 0 < 2 * (M : ℝ) * |e n| := mul_pos (mul_pos (by norm_num) hM') hpos
    have hLe : 2 / |e (n + 1)| ≤ 1 / (2 * M * |e n|) := by
      have hn1 : 0 < |e (n + 1)| := lt_of_lt_of_le h4 (hr n (by omega))
      rw [div_le_div_iff₀ hn1 h2M]
      have := hr n (by omega)
      nlinarith
    refine ⟨α', fun u hu1 hu2 k hk => ?_⟩
    have hu2' : u ≤ α' + 1 / (2 * M * |e n|) := by linarith
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hα u (by linarith) (by linarith) k hk
    · exact h3 u hu1 hu2'

/-- If the residues `fract (r k)`, `k < 2m`, occupy all `2m` cells, every shift lands one of them
in any prescribed cell of length `1/m`. -/
theorem cover (m : ℕ) (hm : 0 < m) (r : ℕ → ℝ)
    (hr : ∀ k, k < 2 * m → (k : ℝ) ≤ (2 * m : ℝ) * Int.fract (r k) ∧
      (2 * m : ℝ) * Int.fract (r k) < k + 1)
    (z : ℝ) (i : ℕ) (hi : i < m) :
    ∃ k, k < 2 * m ∧ (i : ℝ) ≤ m * Int.fract (z + r k) ∧ (m : ℝ) * Int.fract (z + r k) < i + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  set K : ℤ := ⌈2 * (i : ℝ) - 2 * m * Int.fract z⌉ with hK
  have hK1 : 2 * (i : ℝ) - 2 * m * Int.fract z ≤ K := Int.le_ceil _
  have hK2 : (K : ℝ) < 2 * (i : ℝ) - 2 * m * Int.fract z + 1 := Int.ceil_lt_add_one _
  have hN : (0 : ℤ) < 2 * (m : ℤ) := by omega
  set q : ℤ := K / (2 * (m : ℤ)) with hq
  set kk : ℤ := K % (2 * (m : ℤ)) with hkk
  have hk0 : 0 ≤ kk := Int.emod_nonneg _ hN.ne'
  have hk1 : kk < 2 * (m : ℤ) := Int.emod_lt_of_pos _ hN
  have hKq : kk + 2 * (m : ℤ) * q = K := Int.emod_add_mul_ediv K (2 * (m : ℤ))
  refine ⟨kk.toNat, by omega, ?_⟩
  have hkn : ((kk.toNat : ℕ) : ℤ) = kk := Int.toNat_of_nonneg hk0
  have hkr : ((kk.toNat : ℕ) : ℝ) = (kk : ℝ) := by exact_mod_cast hkn
  obtain ⟨hr1, hr2⟩ := hr kk.toNat (by omega)
  rw [hkr] at hr1 hr2
  have hKqR : (kk : ℝ) + 2 * m * q = K := by exact_mod_cast hKq
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have lo : (i : ℝ) ≤ m * (Int.fract z + Int.fract (r kk.toNat) + q) := by linarith
  have up : (m : ℝ) * (Int.fract z + Int.fract (r kk.toNat) + q) < i + 1 := by linarith
  have hw : Int.fract (z + r kk.toNat) = Int.fract z + Int.fract (r kk.toNat) + q := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, ⌊z⌋ + ⌊r kk.toNat⌋ - q, ?_⟩
    · exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hm'
    · exact lt_of_mul_lt_mul_left (by rw [mul_one]; linarith) hm'.le
    · have e1 := Int.floor_add_fract z
      have e2 := Int.floor_add_fract (r kk.toNat)
      push_cast
      linarith
  rw [hw]
  exact ⟨lo, up⟩

/-- Base point and geometrically separated offsets inside an infinite set of reals. -/
theorem seq (X : Set ℝ) (hX : X.Infinite) (M : ℕ) (hM : 0 < M) :
    ∃ b : ℝ, ∃ e : ℕ → ℝ, (∀ j, j < M → e j ≠ 0) ∧
      (∀ j, j < M → 4 * M * |e j| ≤ |e (j + 1)|) ∧ ∀ j, j < M → b + e j ∈ X := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases hb : ∃ R : ℝ, ∀ x ∈ X, |x| ≤ R
  · obtain ⟨R, hR⟩ := hb
    have hsub : X ⊆ Set.Icc (-R) R := fun x hx => abs_le.mp (hR x hx)
    obtain ⟨b, -, hacc⟩ := hX.exists_accPt_of_subset_isCompact isCompact_Icc hsub
    rw [accPt_iff_nhds] at hacc
    have hpick : ∀ r : ℝ, 0 < r → ∃ y, y ∈ X ∧ y ≠ b ∧ |y - b| < r := by
      intro r hr
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hacc (Metric.ball b r) (Metric.ball_mem_nhds b hr)
      exact ⟨y, hy2, hy3, by simpa [Real.dist_eq] using hy1⟩
    choose! g hg using hpick
    let d : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ) (g 1 - b)
      (fun _ x => g (|x| / (4 * M)) - b) j
    have hd0 : d 0 = g 1 - b := rfl
    have hdS : ∀ j, d (j + 1) = g (|d j| / (4 * M)) - b := fun j => rfl
    have hdpos : ∀ j, 0 < |d j| ∧ b + d j ∈ X := by
      intro j
      induction j with
      | zero =>
        obtain ⟨h1, h2, -⟩ := hg 1 one_pos
        rw [hd0]
        exact ⟨abs_pos.mpr (sub_ne_zero.mpr h2), by simpa using h1⟩
      | succ j ih =>
        obtain ⟨h1, h2, -⟩ := hg (|d j| / (4 * M)) (div_pos ih.1 (by linarith))
        rw [hdS]
        exact ⟨abs_pos.mpr (sub_ne_zero.mpr h2), by simpa using h1⟩
    have hdlt : ∀ j, 4 * M * |d (j + 1)| < |d j| := by
      intro j
      obtain ⟨-, -, h3⟩ := hg (|d j| / (4 * M)) (div_pos (hdpos j).1 (by linarith))
      rw [hdS]
      rw [lt_div_iff₀ (by linarith)] at h3
      linarith
    refine ⟨b, fun j => d (M - j), ?_, ?_, ?_⟩
    · intro j _
      exact abs_pos.mp (hdpos _).1
    · intro j hj
      have h := hdlt (M - (j + 1))
      have e1 : M - (j + 1) + 1 = M - j := by omega
      rw [e1] at h
      exact h.le
    · intro j _
      exact (hdpos _).2
  · push Not at hb
    choose! g hg using hb
    let e : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ) (g 0) (fun _ x => g (4 * M * |x|)) j
    have he0 : e 0 = g 0 := rfl
    have heS : ∀ j, e (j + 1) = g (4 * M * |e j|) := fun j => rfl
    have hmem : ∀ j, e j ∈ X ∧ 0 < |e j| := by
      intro j
      induction j with
      | zero => rw [he0]; exact ⟨(hg 0).1, (hg 0).2⟩
      | succ j ih =>
        rw [heS]
        refine ⟨(hg _).1, lt_of_le_of_lt (by have := ih.2; positivity) (hg _).2⟩
    refine ⟨0, e, fun j _ => abs_pos.mp (hmem j).2, fun j _ => ?_, fun j _ => ?_⟩
    · rw [heS]; exact (hg _).2.le
    · simpa using (hmem j).1

end Erdos120Avoid

open MeasureTheory in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R2.H2 := by
  intro A E hA hE hEfin c hc ε hε
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hε.ne' hEfin.ne
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set X : Set ℝ := (fun x => c * x) '' A with hX
  have hXinf : X.Infinite :=
    Set.Infinite.image (mul_right_injective₀ hc).injOn hA
  obtain ⟨b, e, he, hr, hmem⟩ := Erdos120Avoid.seq X hXinf (2 * m) (by omega)
  obtain ⟨u, hu⟩ := Erdos120Avoid.nested (2 * m) (by omega) e he hr (2 * m) le_rfl
  have h2e : (0 : ℝ) ≤ 2 / |e (2 * m)| := by positivity
  have hres := hu u le_rfl (by linarith)
  let Q : ℕ → Set ℝ := fun i => (fun x : ℝ => ⌊(m : ℝ) * Int.fract (x * u)⌋) ⁻¹' {(i : ℤ)}
  have hQm : ∀ i, MeasurableSet (Q i) := by
    intro i
    have hf : Measurable (fun x : ℝ => ⌊(m : ℝ) * Int.fract (x * u)⌋) :=
      ((measurable_id.mul_const u).fract.const_mul _).floor
    exact hf (measurableSet_singleton _)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m)) (fun i => E ∩ Q i) := by
    intro i _ j _ hij
    show Disjoint (E ∩ Q i) (E ∩ Q j)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : ⌊(m : ℝ) * Int.fract (x * u)⌋ = (i : ℤ) := hx1.2
    have h2 : ⌊(m : ℝ) * Int.fract (x * u)⌋ = (j : ℤ) := hx2.2
    rw [h1] at h2
    exact hij (by exact_mod_cast h2)
  have hsmall : ∃ i, i < m ∧ volume (E ∩ Q i) ≤ ε := by
    by_contra hcon
    push Not at hcon
    have hsum : (Finset.range m).card • ε ≤ ∑ i ∈ Finset.range m, volume (E ∩ Q i) :=
      Finset.card_nsmul_le_sum _ _ _ fun i hi => (hcon i (Finset.mem_range.mp hi)).le
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    have hU : ∑ i ∈ Finset.range m, volume (E ∩ Q i) ≤ volume E :=
      calc ∑ i ∈ Finset.range m, volume (E ∩ Q i)
          = volume (⋃ i ∈ Finset.range m, E ∩ Q i) :=
            (measure_biUnion_finset hdisj fun i _ => hE.inter (hQm i)).symm
        _ ≤ volume E := measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_left)
    exact absurd (lt_of_lt_of_le hm (hsum.trans hU)) (lt_irrefl _)
  obtain ⟨i, hi, hvol⟩ := hsmall
  refine ⟨E ∩ Q i, hE.inter (hQm i), hvol, ?_⟩
  intro t hsub
  have hres' : ∀ k, k < 2 * m → (k : ℝ) ≤ (2 * m : ℝ) * Int.fract (e k * u) ∧
      (2 * m : ℝ) * Int.fract (e k * u) < k + 1 := by
    intro k hk
    have := hres k hk
    push_cast at this
    exact this
  obtain ⟨k, hk, hk1, hk2⟩ :=
    Erdos120Avoid.cover m hm0 (fun k => e k * u) hres' ((b + t) * u) i hi
  obtain ⟨a, ha, hab⟩ := hmem k hk
  have himg : c * a + t ∈ (fun x => c * x + t) '' A := ⟨a, ha, rfl⟩
  have hin := hsub himg
  apply hin.2
  refine ⟨hin.1, ?_⟩
  show ⌊(m : ℝ) * Int.fract ((c * a + t) * u)⌋ = (i : ℤ)
  have hx : (c * a + t) * u = (b + t) * u + e k * u := by
    have : c * a = b + e k := hab
    rw [this]; ring
  rw [hx, Int.floor_eq_iff]
  push_cast
  exact ⟨hk1, hk2⟩
