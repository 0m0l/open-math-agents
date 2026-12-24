import OMAStatements.S_arxiv_2607_10971
import Mathlib

/-!
# Reduction of arxiv-2607.10971 (Gath's conjecture, as stated by Mao and Yang) to shell sums

Notation of the statement file: `latticeCount q t` is the number of points `(z, s)` of
`Z ^ (2 q) × Z` with `|z| ^ 4 + s ^ 2 ≤ t ^ 4`, `unitBallVolume q` is the Lebesgue volume of the
unit Cygan-Koranyi ball, `discrepancy q t = latticeCount q t - unitBallVolume q * t ^ (2 q + 2)`,
and `AdmissibleExponent q κ` says `|discrepancy q t| ≤ C * t ^ κ` for all large `t`. The conjecture
says that for `q ≥ 3` the infimum of the admissible exponents is `2 q - 1`.

Write `r(k)` for the number of `v` in `Z ^ (2 q)` with `|v| ^ 2 = k`, and

  `N(t) = ∑_{k ≤ t ^ 2} r(k) * (2 * ⌊sqrt (t ^ 4 - k ^ 2)⌋ + 1)`.

Proved here, with no hypothesis:

* `latticeCount_eq_shell_sum`: `latticeCount q t = N(t)` for every `q` and every real `t`.
* `latticeCount_eq_of_floor_eq`: `latticeCount q t` depends on `t` only through `⌊t ^ 4⌋`.
* `unitBallVolume_pos`: `0 < unitBallVolume q` (the ball is bounded and contains an open set).
* `discrepancy_gap`: between two radii with the same `⌊t ^ 4⌋` the count does not move, so the
  discrepancy drops by at least `unitBallVolume q * t ^ (2 q - 2) * (t' ^ 4 - t ^ 4)`.
* `not_admissible_of_lt`: for `q ≥ 2` no exponent below `2 q - 2` is admissible.
* `admissible_mono`: the admissible exponents are closed upwards.

The conjecture then follows from two statements about `N(t)`:

* `H1` (open): `|N(t) - unitBallVolume q * t ^ (2 q + 2)| ≤ C * t ^ (2 q - 1 + ε)` for every
  `ε > 0`. The best known exponent is `2 q - 1 + 241 / 753` for `q ≥ 4` (Mao, Yang) and
  `2 q - 2 / 3` for `q = 3` (Gath).
* `H2` (known, Gath 2022, not proved here): for `2 q - 2 ≤ κ < 2 q - 1` the same difference is
  not `O(t ^ κ)`. Gath proves `Ω(t ^ (2 q - 1) (log t) ^ (1 / 4) (log log t) ^ (1 / 8))`.
  Exponents below `2 q - 2` are handled here by `not_admissible_of_lt`.

`H1_of_conjecture` and `H2_of_conjecture` give both statements back, so the conjecture is
equivalent to `H1 ∧ H2` (`conjecture_iff`).
-/

namespace OMA.R_arxiv_2607_10971_R1

open OMA.S_arxiv_2607_10971

/-- The upper bound of the conjecture, written with the shell sum. Open. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    |((∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
        {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
          (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ) -
      unitBallVolume q * t ^ (2 * q + 2)| ≤ C * t ^ (2 * (q : ℝ) - 1 + ε)

/-- The lower bound of the conjecture in the window `2 q - 2 ≤ κ < 2 q - 1`, written with the shell
sum. Known (Gath 2022). -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ κ : ℝ, 2 * (q : ℝ) - 2 ≤ κ → κ < 2 * (q : ℝ) - 1 →
    ∀ C T : ℝ, 0 < C → 1 ≤ T → ∃ t : ℝ, T ≤ t ∧
      C * t ^ κ <
        |((∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
            {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
              (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ) -
          unitBallVolume q * t ^ (2 * q + 2)|

/-! ### Admissible exponents -/

/-- The admissible exponents are closed upwards. -/
theorem admissible_mono {q : ℕ} {κ κ' : ℝ} (h : κ ≤ κ') (hκ : AdmissibleExponent q κ) :
    AdmissibleExponent q κ' := by
  obtain ⟨C, T, hC, hT, hb⟩ := hκ
  refine ⟨C, T, hC, hT, fun t ht => (hb t ht).trans ?_⟩
  have h1 : (1 : ℝ) ≤ t := hT.trans ht
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 h) hC.le

/-! ### Lattice points: integrality, finiteness -/

/-- The fourth power of the gauge of a lattice point is an integer. -/
theorem gauge_cast {q : ℕ} (z : LatticePoint q) :
    gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) =
      (((∑ i, z.1 i ^ 2) ^ 2 + z.2 ^ 2 : ℤ) : ℝ) := by
  simp [gaugeFourth]

/-- The count depends on `t` only through `⌊t ^ 4⌋`. -/
theorem latticeCount_eq_of_floor_eq {q : ℕ} {t t' : ℝ} (h : ⌊t ^ 4⌋ = ⌊t' ^ 4⌋) :
    latticeCount q t = latticeCount q t' := by
  have hset : {z : LatticePoint q | gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t ^ 4} =
      {z : LatticePoint q | gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t' ^ 4} := by
    ext z
    show gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t ^ 4 ↔
      gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t' ^ 4
    rw [gauge_cast, ← Int.le_floor, ← Int.le_floor, h]
  unfold latticeCount
  rw [hset]

/-- Coordinates of a lattice point of gauge at most `G` are at most `G` in absolute value. -/
theorem lattice_bounds {q : ℕ} (z : LatticePoint q) (G : ℤ)
    (h : (∑ i, z.1 i ^ 2) ^ 2 + z.2 ^ 2 ≤ G) :
    (∀ i, -G ≤ z.1 i ∧ z.1 i ≤ G) ∧ -G ≤ z.2 ∧ z.2 ≤ G := by
  have h1 := Int.le_self_sq (∑ i, z.1 i ^ 2)
  have h2 := Int.le_self_sq z.2
  have h3 := Int.le_self_sq (-z.2)
  have h4 := sq_nonneg z.2
  have h5 := sq_nonneg (∑ i, z.1 i ^ 2)
  refine ⟨fun i => ?_, by nlinarith, by nlinarith⟩
  have h6 : z.1 i ^ 2 ≤ ∑ j, z.1 j ^ 2 :=
    Finset.single_le_sum (f := fun j => z.1 j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h7 := Int.le_self_sq (z.1 i)
  have h8 := Int.le_self_sq (-(z.1 i))
  constructor <;> nlinarith

/-- The lattice points of a gauge ball form a finite set. -/
theorem latticeBall_finite (q : ℕ) (t : ℝ) :
    {z : LatticePoint q | gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t ^ 4}.Finite := by
  refine ((Set.finite_Icc (fun _ : Fin (2 * q) => -⌊t ^ 4⌋) (fun _ : Fin (2 * q) => ⌊t ^ 4⌋)).prod
    (Set.finite_Icc (-⌊t ^ 4⌋) ⌊t ^ 4⌋)).subset ?_
  intro z hz
  have hz2 : gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t ^ 4 := hz
  rw [gauge_cast] at hz2
  obtain ⟨h1, h2, h3⟩ := lattice_bounds z _ (Int.le_floor.mpr hz2)
  exact Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨fun i => (h1 i).1, fun i => (h1 i).2⟩,
    Set.mem_Icc.mpr ⟨h2, h3⟩⟩

/-! ### The shell decomposition -/

/-- An integer `s` has `s ^ 2 ≤ A` exactly when `|s| ≤ ⌊sqrt A⌋`. -/
theorem int_sq_le_iff (s : ℤ) {A : ℝ} (hA : 0 ≤ A) :
    (s : ℝ) ^ 2 ≤ A ↔ -(⌊Real.sqrt A⌋₊ : ℤ) ≤ s ∧ s ≤ (⌊Real.sqrt A⌋₊ : ℤ) := by
  have hfl : (⌊Real.sqrt A⌋₊ : ℤ) = ⌊Real.sqrt A⌋ :=
    Int.natCast_floor_eq_floor (Real.sqrt_nonneg A)
  rw [Real.sq_le hA, hfl]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((-s : ℤ) : ℝ) ≤ Real.sqrt A := by push_cast; linarith
    have h4 := Int.le_floor.mpr h3
    exact ⟨by omega, Int.le_floor.mpr h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : ((-s : ℤ) : ℝ) ≤ Real.sqrt A := Int.le_floor.mp (by omega)
    push_cast at h3
    exact ⟨by linarith, Int.le_floor.mp h2⟩

/-- Exact shell decomposition of the lattice point count: sort the points `(z, s)` by `k = |z| ^ 2`.
For each `k ≤ t ^ 2` there are `r(k)` choices of `z` and `2 * ⌊sqrt (t ^ 4 - k ^ 2)⌋ + 1` of `s`. -/
theorem latticeCount_eq_shell_sum (q : ℕ) (t : ℝ) :
    latticeCount q t = ∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
      {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
        (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) := by
  have hfin := latticeBall_finite q t
  have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hmaps : ∀ z ∈ hfin.toFinset,
      (fun z : LatticePoint q => (∑ i, z.1 i ^ 2).toNat) z ∈ Finset.range (⌊t ^ 2⌋₊ + 1) := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    have hz2 : (∑ i, (z.1 i : ℝ) ^ 2) ^ 2 + (z.2 : ℝ) ^ 2 ≤ t ^ 4 := hz
    have hσ : (0 : ℤ) ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have ha : (∑ i, (z.1 i : ℝ) ^ 2) ≤ t ^ 2 := by
      by_contra hcon
      have hcon' := not_le.mp hcon
      nlinarith [sq_nonneg (z.2 : ℝ), sq_nonneg t]
    have hcast : (((∑ i, z.1 i ^ 2).toNat : ℕ) : ℝ) = ∑ i, (z.1 i : ℝ) ^ 2 := by
      have h1 : (((∑ i, z.1 i ^ 2).toNat : ℕ) : ℤ) = ∑ i, z.1 i ^ 2 := Int.toNat_of_nonneg hσ
      have h2 := congrArg (Int.cast : ℤ → ℝ) h1
      push_cast at h2
      exact h2
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
    rw [hcast]
    exact ha
  unfold latticeCount
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise
      (f := fun z : LatticePoint q => (∑ i, z.1 i ^ 2).toNat) (fun z hz => hmaps z hz)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ ⌊t ^ 2⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkr : (k : ℝ) ≤ t ^ 2 := (Nat.cast_le.mpr hk').trans (Nat.floor_le ht2)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : 0 ≤ t ^ 4 - (k : ℝ) ^ 2 := by nlinarith [sq_nonneg t]
  have hset : (↑(hfin.toFinset.filter fun z : LatticePoint q => (∑ i, z.1 i ^ 2).toNat = k) :
        Set (LatticePoint q)) =
      {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)} ×ˢ
        Set.Icc (-(⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ : ℤ))
          (⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ : ℤ) := by
    ext ⟨v, s⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Icc]
    have hσ : (0 : ℤ) ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    constructor
    · rintro ⟨hz, hkz⟩
      have hk1 : ∑ i, v i ^ 2 = (k : ℤ) := by omega
      have hk2 : (∑ i, (v i : ℝ) ^ 2) = (k : ℝ) := by
        have h2 := congrArg (Int.cast : ℤ → ℝ) hk1
        push_cast at h2
        exact h2
      have hz2 : (∑ i, (v i : ℝ) ^ 2) ^ 2 + (s : ℝ) ^ 2 ≤ t ^ 4 := hz
      rw [hk2] at hz2
      exact ⟨hk1, (int_sq_le_iff s hA).mp (by linarith)⟩
    · rintro ⟨hk1, hs⟩
      have hk2 : (∑ i, (v i : ℝ) ^ 2) = (k : ℝ) := by
        have h2 := congrArg (Int.cast : ℤ → ℝ) hk1
        push_cast at h2
        exact h2
      have hs2 := (int_sq_le_iff s hA).mpr hs
      refine ⟨?_, by omega⟩
      show (∑ i, (v i : ℝ) ^ 2) ^ 2 + (s : ℝ) ^ 2 ≤ t ^ 4
      rw [hk2]
      linarith
  have hcard : (hfin.toFinset.filter fun z : LatticePoint q => (∑ i, z.1 i ^ 2).toNat = k).card =
      {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
        (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) := by
    rw [← Set.ncard_coe_finset, hset, Set.ncard_prod]
    congr 1
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  exact hcard

/-- The discrepancy, written with the shell sum. -/
theorem discrepancy_eq_shell (q : ℕ) (t : ℝ) :
    discrepancy q t =
      ((∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
        {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
          (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ) -
      unitBallVolume q * t ^ (2 * q + 2) := by
  unfold discrepancy
  rw [latticeCount_eq_shell_sum]

/-! ### The volume of the unit ball is positive -/

theorem continuous_gaugeFourth (q : ℕ) : Continuous (gaugeFourth (q := q)) := by
  unfold gaugeFourth
  fun_prop

/-- The unit gauge ball lies in the closed unit ball of the sup norm. -/
theorem unitBall_subset (q : ℕ) :
    {x : Point q | gaugeFourth x ≤ 1} ⊆ Metric.closedBall (0 : Point q) 1 := by
  intro x hx
  have hx' : (∑ i, (x.1 i) ^ 2) ^ 2 + x.2 ^ 2 ≤ 1 := hx
  have hS : 0 ≤ ∑ i, (x.1 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw : x.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (∑ i, (x.1 i) ^ 2)]
  have hS1 : ∑ i, (x.1 i) ^ 2 ≤ 1 := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith [sq_nonneg x.2]
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : (x.1 i) ^ 2 ≤ ∑ j, (x.1 j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x.1 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x.1 i - 1), sq_nonneg (x.1 i + 1)]
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x.2 - 1), sq_nonneg (x.2 + 1)]

/-- The unit Cygan-Koranyi ball has positive (and finite) Lebesgue volume. -/
theorem unitBallVolume_pos (q : ℕ) : 0 < unitBallVolume q := by
  unfold unitBallVolume
  have hfin : MeasureTheory.volume {x : Point q | gaugeFourth x ≤ 1} < ⊤ :=
    (Metric.isBounded_closedBall.subset (unitBall_subset q)).measure_lt_top
  have hopen : IsOpen {x : Point q | gaugeFourth x < 1} :=
    isOpen_lt (continuous_gaugeFourth q) continuous_const
  have hne : {x : Point q | gaugeFourth x < 1}.Nonempty :=
    ⟨0, by show gaugeFourth (0 : Point q) < 1; simp [gaugeFourth]⟩
  have hpos : 0 < MeasureTheory.volume {x : Point q | gaugeFourth x < 1} :=
    hopen.measure_pos _ hne
  have hle : MeasureTheory.volume {x : Point q | gaugeFourth x < 1} ≤
      MeasureTheory.volume {x : Point q | gaugeFourth x ≤ 1} :=
    MeasureTheory.measure_mono (by
      intro x hx
      have hx' : gaugeFourth x < 1 := hx
      show gaugeFourth x ≤ 1
      exact hx'.le)
  exact ENNReal.toReal_pos (hpos.trans_le hle).ne' hfin.ne

/-! ### The unconditional lower bound `2 q - 2` -/

theorem rpow_quarter_pow_four {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

/-- Between two radii with the same `⌊t ^ 4⌋` the count is constant and the main term grows. -/
theorem discrepancy_gap {q : ℕ} (hq : 1 ≤ q) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t')
    (hfl : ⌊t ^ 4⌋ = ⌊t' ^ 4⌋) :
    unitBallVolume q * (t ^ (2 * q - 2) * (t' ^ 4 - t ^ 4)) ≤
      discrepancy q t - discrepancy q t' := by
  have hV := (unitBallVolume_pos q).le
  have hN : latticeCount q t = latticeCount q t' := latticeCount_eq_of_floor_eq hfl
  have hsplit : 2 * q + 2 = (2 * q - 2) + 4 := by omega
  have h1 : t ^ (2 * q - 2) ≤ t' ^ (2 * q - 2) := pow_le_pow_left₀ ht htt _
  have h2 : 0 ≤ t' ^ 4 := by positivity
  have h3 : t ^ (2 * q - 2) * (t' ^ 4 - t ^ 4) ≤ t' ^ (2 * q + 2) - t ^ (2 * q + 2) := by
    rw [hsplit, pow_add, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hV
  unfold discrepancy
  rw [hN]
  linarith

/-- No exponent below `2 q - 2` is admissible. The count is an integer-valued step function that
is constant while `t ^ 4` runs from `n` to `n + 1 / 2`, and the main term grows by about
`unitBallVolume q * t ^ (2 q - 2) / 2` there. -/
theorem not_admissible_of_lt {q : ℕ} (hq : 2 ≤ q) {κ : ℝ} (hκ : κ < 2 * (q : ℝ) - 2) :
    ¬ AdmissibleExponent q κ := by
  intro hadm
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = max κ 0 := ⟨_, rfl⟩
  have hκ'lt : κ' < 2 * (q : ℝ) - 2 := by rw [hκ']; exact max_lt hκ (by linarith)
  have hκ'0 : 0 ≤ κ' := by rw [hκ']; exact le_max_right _ _
  have hle : κ ≤ κ' := by rw [hκ']; exact le_max_left _ _
  obtain ⟨C, T, hC, hT, hb⟩ := admissible_mono hle hadm
  have hV := unitBallVolume_pos q
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * (q : ℝ) - 2 - κ' := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hf : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hg : Filter.Tendsto (fun n : ℕ => unitBallVolume q * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ δ)
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hδ0).comp hf).const_mul_atTop hV
  obtain ⟨n, hnT0, hnB0, hn1⟩ := ((hf.eventually_ge_atTop T).and
    ((hg.eventually_gt_atTop (2 * C * (1 + 2 ^ κ'))).and (Filter.eventually_ge_atTop 1))).exists
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = ((n : ℝ) + 1 / 2) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hnT : T ≤ t := by rw [ht]; exact hnT0
  have hnB : 2 * C * (1 + 2 ^ κ') < unitBallVolume q * t ^ δ := by rw [ht]; exact hnB0
  have ht4 : t ^ 4 = n := by rw [ht]; exact rpow_quarter_pow_four (by linarith)
  have ht'4 : t' ^ 4 = (n : ℝ) + 1 / 2 := by rw [ht']; exact rpow_quarter_pow_four (by linarith)
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos (by linarith) _
  have htt' : t ≤ t' := by
    rw [ht, ht']
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have ht'0 : 0 ≤ t' := ht0.le.trans htt'
  have ht'2 : t' ≤ 2 * t := by
    by_contra hcon0
    have hcon := not_le.mp hcon0
    have h2t : (0 : ℝ) ≤ 2 * t := by linarith
    have h : (2 * t) ^ 4 < t' ^ 4 := pow_lt_pow_left₀ hcon h2t (by norm_num)
    rw [mul_pow, ht4, ht'4] at h
    norm_num at h
    linarith
  have hfl : ⌊t ^ 4⌋ = ⌊t' ^ 4⌋ := by
    rw [ht4, ht'4, Int.floor_natCast]
    symm
    rw [Int.floor_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  have hgap := discrepancy_gap (q := q) (by omega) ht0.le htt' hfl
  rw [ht'4, ht4] at hgap
  have hhalf : (n : ℝ) + 1 / 2 - n = 1 / 2 := by ring
  rw [hhalf] at hgap
  have hb1 : discrepancy q t ≤ C * t ^ κ' := (le_abs_self _).trans (hb t hnT)
  have hb2 : -discrepancy q t' ≤ C * t' ^ κ' := (neg_le_abs _).trans (hb t' (hnT.trans htt'))
  have hrp : t' ^ κ' ≤ 2 ^ κ' * t ^ κ' := by
    rw [← Real.mul_rpow (by norm_num) ht0.le]
    exact Real.rpow_le_rpow ht'0 ht'2 hκ'0
  have hb3 : C * t' ^ κ' ≤ C * (2 ^ κ' * t ^ κ') := mul_le_mul_of_nonneg_left hrp hC.le
  have hnat : ((2 * q - 2 : ℕ) : ℝ) = κ' + δ := by
    rw [Nat.cast_sub (show 2 ≤ 2 * q by omega), hδ]
    push_cast
    ring
  have hpow : t ^ (2 * q - 2) = t ^ κ' * t ^ δ := by
    rw [← Real.rpow_add ht0, ← hnat, Real.rpow_natCast]
  have htk : 0 < t ^ κ' := Real.rpow_pos_of_pos ht0 _
  rw [hpow] at hgap
  have h6 : t ^ κ' * (unitBallVolume q * t ^ δ) ≤ t ^ κ' * (2 * C * (1 + 2 ^ κ')) := by
    nlinarith [hgap, hb1, hb2, hb3]
  have h7 := le_of_mul_le_mul_left h6 htk
  linarith

/-- `2 q - 2` is a lower bound of the admissible exponents, for every `q ≥ 2`. -/
theorem lower_bound_two_q_sub_two {q : ℕ} (hq : 2 ≤ q) :
    2 * (q : ℝ) - 2 ∈ lowerBounds {κ : ℝ | AdmissibleExponent q κ} :=
  fun _ hκ => not_lt.mp fun h => not_admissible_of_lt hq h hκ

/-! ### The reduction -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_10971.main := by
  intro h1 h2 q hq
  constructor
  · intro κ hκ
    by_contra hlt0
    have hlt := not_le.mp hlt0
    by_cases hw : 2 * (q : ℝ) - 2 ≤ κ
    · obtain ⟨C, T, hC, hT, hb⟩ := hκ
      obtain ⟨t, htT, hlt2⟩ := h2 q hq κ hw hlt C T hC hT
      have h3 := hb t htT
      rw [discrepancy_eq_shell q t] at h3
      linarith
    · exact not_admissible_of_lt (by omega) (not_le.mp hw) hκ
  · intro b hb
    by_contra hlt0
    have hlt := not_le.mp hlt0
    obtain ⟨C, T, hC, hT, hbd⟩ := h1 q hq ((b - (2 * (q : ℝ) - 1)) / 2) (by linarith)
    have hadm : AdmissibleExponent q (2 * (q : ℝ) - 1 + (b - (2 * (q : ℝ) - 1)) / 2) :=
      ⟨C, T, hC, hT, fun t ht => by rw [discrepancy_eq_shell q t]; exact hbd t ht⟩
    have h3 := hb hadm
    linarith

/-- The conjecture gives `H1` back. -/
theorem H1_of_conjecture (h : type_of% @OMA.S_arxiv_2607_10971.main) : H1 := by
  intro q hq ε hε
  have hglb := h q hq
  have hnot : ¬ (2 * (q : ℝ) - 1 + ε) ∈ lowerBounds {κ : ℝ | AdmissibleExponent q κ} := by
    intro hmem
    have h3 := hglb.2 hmem
    linarith
  obtain ⟨κ, hκ, hlt⟩ : ∃ κ : ℝ, AdmissibleExponent q κ ∧ κ < 2 * (q : ℝ) - 1 + ε := by
    by_contra hno
    apply hnot
    intro κ hκ
    exact not_lt.mp fun hlt => hno ⟨κ, hκ, hlt⟩
  obtain ⟨C, T, hC, hT, hb⟩ := admissible_mono hlt.le hκ
  exact ⟨C, T, hC, hT, fun t ht => by rw [← discrepancy_eq_shell q t]; exact hb t ht⟩

/-- The conjecture gives `H2` back. -/
theorem H2_of_conjecture (h : type_of% @OMA.S_arxiv_2607_10971.main) : H2 := by
  intro q hq κ _ hκ C T hC hT
  by_contra hno
  have hadm : AdmissibleExponent q κ :=
    ⟨C, T, hC, hT, fun t ht => by
      rw [discrepancy_eq_shell q t]
      exact not_lt.mp fun hlt => hno ⟨t, ht, hlt⟩⟩
  have h3 := (h q hq).1 hadm
  linarith

/-- The conjecture is equivalent to the two hypotheses together. -/
theorem conjecture_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_arxiv_2607_10971.main :=
  ⟨fun h => main h.1 h.2, fun h => ⟨H1_of_conjecture h, H2_of_conjecture h⟩⟩

end OMA.R_arxiv_2607_10971_R1
