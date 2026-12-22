import OMAStatements.S_oeis_a339827

namespace OMA.S_oeis_a339827

open Set

open scoped goldenRatio
private abbrev CircleOne := AddCircle (1 : ℝ)

private noncomputable def digit (x : ℝ) : ℤ := 2 - ⌊x + φ⌋ + ⌊x⌋

private noncomputable def bisection (offset n : ℕ) : ℤ :=
  fibonacciWord (2 * n + offset)

private noncomputable def phase (offset start : ℕ) : ℝ :=
  (2 * (start : ℝ) + (offset : ℝ) + 1) * φ

private theorem bisection_eq (offset start j : ℕ) :
    bisection offset (start + j) = digit (phase offset start + (j : ℝ) * (2 * φ)) := by
  have h₁ : (((2 * (start + j) + offset : ℕ) : ℝ) + 1) * φ =
      phase offset start + (j : ℝ) * (2 * φ) := by
    unfold phase
    push_cast
    ring
  have h₂ : (((2 * (start + j) + offset : ℕ) : ℝ) + 2) * φ =
      phase offset start + (j : ℝ) * (2 * φ) + φ := by
    unfold phase
    push_cast
    ring
  simp only [bisection, fibonacciWord, digit, h₁, h₂]

private theorem digit_add_int (x : ℝ) (z : ℤ) : digit (x + z) = digit x := by
  unfold digit
  rw [show x + (z : ℝ) + φ = x + φ + z by ring]
  simp only [Int.floor_add_intCast]
  ring

private theorem hit_interval (base low high : ℝ) (h : low < high) :
    ∃ j : ℕ, ∃ z : ℤ,
      base + (j : ℝ) * (2 * φ) - z ∈ Ioo low high := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let q : ℝ → CircleOne := fun x => (x : CircleOne)
  have hirr : Irrational (2 * φ) := by
    simpa using Real.goldenRatio_irrational.natCast_mul (m := 2) (by decide)
  have hdZ : DenseRange (fun k : ℤ => k • q (2 * φ)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)
  have hd : DenseRange (fun j : ℕ => j • q (2 * φ)) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  have hOpen : IsOpen (q '' Ioo (low - base) (high - base)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hNe : (q '' Ioo (low - base) (high - base)).Nonempty :=
    (nonempty_Ioo.mpr (sub_lt_sub_right h base)).image _
  obtain ⟨j, w, hw, heq⟩ := hd.exists_mem_open hOpen hNe
  have hwEq : q ((j : ℝ) * (2 * φ)) = q w := by
    calc
      q ((j : ℝ) * (2 * φ)) = j • q (2 * φ) := by
        change (↑((j : ℝ) * (2 * φ)) : CircleOne) = j • (↑(2 * φ) : CircleOne)
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      _ = q w := heq.symm
  have hzero : (↑((j : ℝ) * (2 * φ) - w) : CircleOne) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr hwEq
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  have hz' : (z : ℝ) = (j : ℝ) * (2 * φ) - w := by simpa [zsmul_eq_mul] using hz
  refine ⟨j, z, ?_⟩
  rw [hz']
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

private theorem floor_stable {x d : ℝ} (hd : 0 ≤ d)
    (h : d < (⌊x⌋ : ℝ) + 1 - x) : ⌊x + d⌋ = ⌊x⌋ :=
  Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le x], by linarith⟩

private theorem block_stable (base : ℝ) (length : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ j < length, ∀ d : ℝ, 0 ≤ d → d < δ →
        digit (base + (j : ℝ) * (2 * φ) + d) = digit (base + (j : ℝ) * (2 * φ)) := by
  induction length with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ length ih =>
    obtain ⟨δ, hδ, hstable⟩ := ih
    let x := base + (length : ℝ) * (2 * φ)
    let room := fun t : ℝ => (⌊t⌋ : ℝ) + 1 - t
    have roomPos (t : ℝ) : 0 < room t := sub_pos.mpr (Int.lt_floor_add_one t)
    refine ⟨min δ (min (room x) (room (x + φ))),
      lt_min hδ (lt_min (roomPos x) (roomPos (x + φ))), ?_⟩
    intro j hj d hd hsmall
    by_cases hlt : j < length
    · exact hstable j hlt d hd (hsmall.trans_le (min_le_left _ _))
    have he : j = length := by omega
    subst j
    change digit (x + d) = digit x
    unfold digit
    rw [show x + d + φ = x + φ + d by ring]
    rw [floor_stable hd (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
      floor_stable hd (hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))]

private theorem repeats (a b start length bound : ℕ) :
    ∃ k ≥ bound, sameBlock (bisection a) (bisection b) start k length := by
  obtain ⟨δ, hδ, hstable⟩ := block_stable (phase a start) length
  obtain ⟨j, z, hj⟩ := hit_interval (phase b bound - phase a start) 0 δ hδ
  let d := phase b bound - phase a start + (j : ℝ) * (2 * φ) - (z : ℝ)
  have hd : 0 < d ∧ d < δ := hj
  refine ⟨bound + j, by omega, ?_⟩
  intro i hi
  rw [bisection_eq a start i, bisection_eq b (bound + j) i]
  rw [show phase b (bound + j) + (i : ℝ) * (2 * φ) =
      phase a start + (i : ℝ) * (2 * φ) + d + (z : ℝ) by
        dsimp [phase, d]; push_cast; ring,
    digit_add_int, hstable i hi d hd.1.le hd.2]

private theorem digit_one {x : ℝ} (hx : 0 ≤ x) (h : x < 2 - φ) : digit x = 1 := by
  have h0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using hx, by norm_num; linarith [Real.one_lt_goldenRatio]⟩
  have h1 : ⌊x + φ⌋ = 1 := Int.floor_eq_iff.mpr
    ⟨by norm_num; linarith [Real.one_lt_goldenRatio], by norm_num; linarith⟩
  norm_num [digit, h0, h1]

private theorem digit_zero {x : ℝ} (hx : 2 - φ ≤ x) (h : x < 1) : digit x = 0 := by
  have h0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by norm_num; linarith [Real.goldenRatio_lt_two], by simpa using h⟩
  have h2 : ⌊x + φ⌋ = 2 := Int.floor_eq_iff.mpr
    ⟨by norm_num; linarith, by norm_num; linarith [Real.goldenRatio_lt_two]⟩
  norm_num [digit, h0, h2]

private theorem mismatch (a b : ℕ) (hopposite : a % 2 ≠ b % 2) (k : ℕ) :
    ∃ j : ℕ, bisection a j ≠ bisection b (k + j) := by
  let difference := phase b k - phase a 0
  let shift := Int.fract difference
  let threshold := 2 - φ
  have hIrr : Irrational difference := by
    let coefficient : ℤ := 2 * (k : ℤ) + b - a
    have hcoef : coefficient ≠ 0 := by unfold coefficient; omega
    have heq : difference = (coefficient : ℝ) * φ := by
      unfold difference phase coefficient
      push_cast
      ring
    rw [heq]
    exact Real.goldenRatio_irrational.intCast_mul hcoef
  have hshift : 0 < shift := Int.fract_pos.mpr (hIrr.ne_int _)
  have hshift_lt : shift < 1 := Int.fract_lt_one _
  have hthreshold : 0 < threshold := sub_pos.mpr Real.goldenRatio_lt_two
  have hthreshold_lt : threshold < 1 := by dsimp [threshold]; linarith [Real.one_lt_goldenRatio]
  have hInterval : max 0 (threshold - shift) < min threshold (1 - shift) := by
    apply lt_min
    · exact max_lt hthreshold (by linarith)
    · exact max_lt (by linarith) (by linarith)
  obtain ⟨j, z, hhit⟩ := hit_interval (phase a 0) _ _ hInterval
  let x := phase a 0 + (j : ℝ) * (2 * φ) - (z : ℝ)
  have hxlo : max 0 (threshold - shift) < x := hhit.1
  have hxhi : x < min threshold (1 - shift) := hhit.2
  have hd1 : digit x = 1 :=
    digit_one ((le_max_left _ _).trans hxlo.le) (hxhi.trans_le (min_le_left _ _))
  have hd0 : digit (x + shift) = 0 := by
    apply digit_zero
    · dsimp [threshold] at hxlo
      linarith [lt_of_le_of_lt (le_max_right 0 (2 - φ - shift)) hxlo]
    · linarith [hxhi.trans_le (min_le_right threshold (1 - shift))]
  refine ⟨j, ?_⟩
  rw [show j = 0 + j by simp, bisection_eq a 0 j]
  rw [zero_add, bisection_eq b k j]
  have hleft : phase a 0 + (j : ℝ) * (2 * φ) = x + (z : ℝ) := by dsimp [x]; ring
  have hright : phase b k + (j : ℝ) * (2 * φ) =
      x + shift + ((z + ⌊difference⌋ : ℤ) : ℝ) := by
    have hf : shift + (⌊difference⌋ : ℝ) = difference := Int.fract_add_floor _
    push_cast
    dsimp [x, difference] at *
    linarith
  rw [hleft, hright, digit_add_int, digit_add_int, hd1, hd0]
  decide

private theorem both_claims (a b : ℕ) (hopposite : a % 2 ≠ b % 2) :
    hasRecurrentBlocksAndUnboundedFirstPositions (bisection a) (bisection b) := by
  classical
  have least_exists (length : ℕ) :
      ∃ k, IsLeast (prefixPositions (bisection a) (bisection b) length) k := by
    have hex : ∃ k, k ∈ prefixPositions (bisection a) (bisection b) length := by
      obtain ⟨k, _, hk⟩ := repeats a b 0 length 0
      exact ⟨k + 1, Nat.succ_pos _, by simpa [prefixPositions] using hk⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩
  refine ⟨fun length _ => least_exists length, ?_, repeats a b⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K, hK⟩
  choose bad hbad using mismatch a b hopposite
  let length := (Finset.range (K + 1)).sup bad + 1
  obtain ⟨k, hk⟩ := least_exists length
  have hpos : 0 < length := Nat.succ_pos _
  have hkK : k ≤ K := hK ⟨length, hpos, hk⟩
  have hi : k - 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hbad_lt : bad (k - 1) < length := Nat.lt_succ_of_le (Finset.le_sup hi)
  have hmatch := hk.1.2 _ hbad_lt
  exact hbad (k - 1) (by simpa using hmatch)

end OMA.S_oeis_a339827

open OMA.S_oeis_a339827 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339827.main := by
  constructor
  · exact both_claims 0 1 (by decide)
  · exact both_claims 1 0 (by decide)
