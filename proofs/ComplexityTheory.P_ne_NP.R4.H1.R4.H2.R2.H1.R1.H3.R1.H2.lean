import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1.H2
-- Credit: @NotoriousPyro

namespace H2Compat

lemma zmod_add_pow_testBit {d r : ℕ} (hr : r < d) (b : ZMod (2 ^ d)) :
    (b + (2 ^ r : ℕ)).val.testBit r = !(b.val.testBit r) ∧
      ∀ t, t < r → (b + (2 ^ r : ℕ)).val.testBit t = b.val.testBit t := by
  have hpowlt : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
  letI : NeZero (2 ^ d) := ⟨Nat.ne_of_gt (Nat.two_pow_pos d)⟩
  have hcast : ((2 ^ r : ℕ) : ZMod (2 ^ d)).val = 2 ^ r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpowlt]
  have hval : (b + (2 ^ r : ℕ)).val = (b.val + 2 ^ r) % 2 ^ d := by
    rw [ZMod.val_add, hcast]
  rw [hval]
  constructor
  · rw [Nat.testBit_mod_two_pow]
    simp only [hr, decide_true, Bool.true_and]
    rw [Nat.add_comm (b.val) (2 ^ r), Nat.testBit_two_pow_add_eq]
  · intro t ht
    rw [Nat.testBit_mod_two_pow]
    have htd : t < d := lt_trans ht hr
    simp only [htd, decide_true, Bool.true_and]
    rw [Nat.add_comm (b.val) (2 ^ r), Nat.testBit_two_pow_add_gt ht]


end H2Compat

/-! Binary weight encoding and the parent reduction's input-bit indexing. -/

namespace BitWeight

open Finset

/-- The little-endian Boolean encoding is equivalent to a finite residue. -/
def bitsEquiv (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) where
  toFun f := ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f⟩
  invFun w := fun i => w.val.testBit i.val
  left_inv f := by
    funext i
    exact Nat.testBit_ofBits_lt f i.val i.isLt
  right_inv w := by
    apply Fin.ext
    change Nat.ofBits (fun i : Fin d => w.val.testBit i.val) = w.val
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt w.isLt]

/-- `Nat.ofBits` is the weighted sum of its little-endian input bits. -/
theorem ofBits_eq_fin_sum {d : ℕ} (f : Fin d → Bool) :
    Nat.ofBits f = ∑ j : Fin d, (f j).toNat * 2 ^ j.val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.ofBits_succ, Fin.sum_univ_succ]
    rw [ih (f ∘ Fin.succ)]
    simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.mul_sum]
    have hsum : (∑ j : Fin d, 2 * ((f j.succ).toNat * 2 ^ j.val)) =
        ∑ j : Fin d, (f j.succ).toNat * 2 ^ (j.val + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [hsum]
    ring

/-- A dropped `List.ofFn` bit is the corresponding input bit in range. -/
theorem drop_ofFn_getD {n : ℕ} (z : Fin n → Bool) (offset idx : ℕ) :
    (((List.ofFn z).drop offset)[idx]?).getD false =
      if h : offset + idx < n then z ⟨offset + idx, h⟩ else false := by
  rw [List.getElem?_drop, List.getElem?_ofFn]
  by_cases h : offset + idx < n <;> simp [h]

/-- All selected indices are in range under the eventual size bound. -/
theorem selected_lt {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (i : Fin (2 * d)) (j : Fin d) : 2 * d + (i.val * d + j.val) < n := by
  have hi : i.val + 1 ≤ 2 * d := i.isLt
  have hidx : i.val * d + j.val < 2 * d * d := by
    calc
      i.val * d + j.val < i.val * d + d := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * d := by ring
      _ ≤ (2 * d) * d := Nat.mul_le_mul_right d hi
      _ = 2 * d * d := by ring
  omega

/-- The selected input bits for one public weight. -/
def selectedBit {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (z : Fin n → Bool) (i : Fin (2 * d)) (j : Fin d) : Bool :=
  z ⟨2 * d + (i.val * d + j.val), selected_lt hbound i j⟩

/-- The exact natural-weight expression used by the parent reduction. -/
def inputWeight {n d : ℕ} (z : Fin n → Bool) (i : Fin (2 * d)) : ℕ :=
  ∑ j ∈ range d,
    ((((List.ofFn z).drop (2 * d))[i.val * d + j]?.getD false).toNat * 2 ^ j)

/-- In range, the parent weight is exactly the selected `Nat.ofBits` value. -/
theorem inputWeight_eq_ofBits {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (z : Fin n → Bool) (i : Fin (2 * d)) :
    inputWeight z i = Nat.ofBits (selectedBit hbound z i) := by
  rw [ofBits_eq_fin_sum]
  unfold inputWeight
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h := selected_lt hbound i j
  rw [drop_ofFn_getD]
  simp only [h, dif_pos, selectedBit]

end BitWeight


namespace NoisyNextBitProofs

open Finset
open scoped BigOperators

/-- The residue-to-bits equivalence in one coordinate. -/
noncomputable def coordEquiv (d : ℕ) [NeZero (2 ^ d)] :
    ZMod (2 ^ d) ≃ (Fin d → Bool) :=
  (ZMod.finEquiv (2 ^ d)).toEquiv.symm.trans (BitWeight.bitsEquiv d).symm

/-- Fixed-width residue vectors are equivalent to flat bit vectors. -/
noncomputable def packEquiv (d : ℕ) [NeZero (2 ^ d)] :
    (Fin (2 * d) → ZMod (2 ^ d)) ≃ (Fin (2 * d * d) → Bool) :=
  (Equiv.piCongrRight (fun _ : Fin (2 * d) => coordEquiv d)).trans
    ((Equiv.curry (Fin (2 * d)) (Fin d) Bool).symm.trans
      (Equiv.arrowCongr (finProdFinEquiv (m := 2 * d) (n := d)) (Equiv.refl Bool)))

lemma finEquiv_apply_cast {q : ℕ} [NeZero q] (i : Fin q) :
    (ZMod.finEquiv q).toEquiv i = (i.val : ZMod q) := by
  cases q with
  | zero => exact (‹NeZero 0›.ne _ rfl).elim
  | succ q =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rfl

lemma finEquiv_symm_apply {q : ℕ} [NeZero q] (b : ZMod q) :
    (ZMod.finEquiv q).toEquiv.symm b = ⟨b.val, ZMod.val_lt b⟩ := by
  apply (ZMod.finEquiv q).toEquiv.injective
  rw [Equiv.apply_symm_apply, finEquiv_apply_cast]
  exact (ZMod.natCast_zmod_val b).symm

lemma coordEquiv_apply {d : ℕ} [NeZero (2 ^ d)] (b : ZMod (2 ^ d)) (j : Fin d) :
    coordEquiv d b j = b.val.testBit j.val := by
  dsimp only [coordEquiv, Equiv.trans_apply]
  rw [finEquiv_symm_apply]
  rfl

lemma packEquiv_apply {d : ℕ} [NeZero (2 ^ d)]
    (b : Fin (2 * d) → ZMod (2 ^ d)) (u : Fin (2 * d * d)) :
    packEquiv d b u =
      (b (finProdFinEquiv.symm u).1).val.testBit (finProdFinEquiv.symm u).2.val := by
  change coordEquiv d (b (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2 = _
  rw [coordEquiv_apply]

lemma packEquiv_list {d : ℕ} [NeZero (2 ^ d)]
    (b : Fin (2 * d) → ZMod (2 ^ d)) :
    List.ofFn (packEquiv d b) =
      (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten := by
  rw [List.ofFn_mul (m := 2 * d) (n := d) (fun u => packEquiv d b u)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [packEquiv_apply]
  let x : Fin (2 * d * d) := ⟨i.val * d + j.val, by
    calc
      i.val * d + j.val < (i.val + 1) * d := by
        exact (Nat.add_lt_add_left j.isLt _).trans_eq (by rw [Nat.add_mul, Nat.one_mul])
      _ ≤ 2 * d * d := by
        exact (Nat.mul_le_mul_right d i.isLt).trans_eq (by ring)⟩
  change (b (finProdFinEquiv.symm x).1).val.testBit (finProdFinEquiv.symm x).2.val = _
  have hx : x = finProdFinEquiv (i, j) := by
    apply Fin.ext
    dsimp only [x, finProdFinEquiv, Equiv.coe_fn_mk]
    simp only [Nat.mul_comm, Nat.add_comm]
  rw [hx, finProdFinEquiv.symm_apply_apply]

lemma ofFn_getElem {L : ℕ} (u : Fin L → Bool) (i : Fin L) :
    (List.ofFn u)[i.val]? = some (u i) := by
  rw [List.getElem?_eq_getElem (by simp [i.isLt])]
  simp


end NoisyNextBitProofs


namespace NoisyBoundary

open Finset
def pack (d : ℕ) (b : Fin (2 * d) → ZMod (2 ^ d)) : List Bool :=
  (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten

lemma pack_eq_ofFn_packEquiv {d : ℕ} [NeZero (2 ^ d)]
    (b : Fin (2 * d) → ZMod (2 ^ d)) :
    pack d b = List.ofFn (NoisyNextBitProofs.packEquiv d b) := by
  simpa only [pack] using (NoisyNextBitProofs.packEquiv_list b).symm

lemma pack_getElem_finProd {d : ℕ} [NeZero (2 ^ d)]
    (b : Fin (2 * d) → ZMod (2 ^ d)) (l : Fin (2 * d)) (j : Fin d) :
    (pack d b)[(finProdFinEquiv (l, j)).val]? =
      some ((b l).val.testBit j.val) := by
  rw [pack_eq_ofFn_packEquiv, NoisyNextBitProofs.ofFn_getElem,
    NoisyNextBitProofs.packEquiv_apply, finProdFinEquiv.symm_apply_apply]

abbrev Offset (d : ℕ) := Fin (2 * d) → Fin (2 ^ d / (16 * d) + 1)

/-- All offsets except one distinguished coordinate. -/
abbrev OtherOffset (d : ℕ) (l : Fin (2 * d)) :=
  {j : Fin (2 * d) // j ≠ l} → Fin (2 ^ d / (16 * d) + 1)

/-- Noisy coordinates with a fixed secret and public weights. -/
def coords (d : ℕ) (wt : Fin (2 * d) → ℕ) (s : ZMod (2 ^ d))
    (e : Offset d) : Fin (2 * d) → ZMod (2 ^ d) :=
  fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val


end NoisyBoundary

namespace NoisyInterior

open Finset
open NoisyBoundary
open scoped BigOperators
lemma pack_getElem_interior {d : ℕ} [NeZero (2 ^ d)]
    (b : Fin (2 * d) → ZMod (2 ^ d)) (l : Fin (2 * d)) (j : Fin d) :
    (pack d b)[l.val * d + j.val]?.getD false = (b l).val.testBit j.val := by
  have h := NoisyBoundary.pack_getElem_finProd b l j
  have hi : (finProdFinEquiv (l, j)).val = l.val * d + j.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hi] at h
  rw [h]
  rfl

def scoreAt (d : ℕ) (wt : Fin (2 * d) → ℕ) (s : ZMod (2 ^ d))
    (test : List Bool → Bool) (l : Fin (2 * d)) (j : ℕ) (e : Offset d)
    (u : Fin (2 * d * d) → Bool) : ℚ :=
  let b := coords d wt s e
  let xs := pack d b
  let i := l.val * d + j
  let trial := List.ofFn u
  let win := test (xs.take i ++ trial.drop i)
  if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0

lemma scoreAt_le_one {d : ℕ} (wt : Fin (2 * d) → ℕ) (s : ZMod (2 ^ d))
    (test : List Bool → Bool) (l : Fin (2 * d)) (j : ℕ) (e : Offset d)
    (u : Fin (2 * d * d) → Bool) : scoreAt d wt s test l j e u ≤ 1 := by
  dsimp only [scoreAt]
  split <;> norm_num

lemma score_pair (win trial bit : Bool) :
    (if (win == (trial == bit)) then (1 : ℚ) else 0) +
      (if (win == (trial == !bit)) then (1 : ℚ) else 0) = 1 := by
  cases win <;> cases trial <;> cases bit <;> norm_num


end NoisyInterior

namespace CoordinateRestricted

open Finset
open scoped BigOperators

/-- A weight not divisible by the next power of two has an odd factor
with sufficiently small two-adic valuation for the one-coordinate theorem. -/
theorem exists_odd_factor_of_not_dvd {d r w : ℕ} (hr : r ≤ d)
    (h : ¬2 ^ (d - r + 1) ∣ w) :
    ∃ a u, a + r ≤ d ∧ Odd u ∧ w = 2 ^ a * u := by
  have hw : w ≠ 0 := by
    intro hw
    subst w
    exact h (dvd_zero _)
  obtain ⟨a, u, hu, hwEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw 2 (by norm_num)
  refine ⟨a, u, ?_, ?_, hwEq⟩
  · by_contra hlt
    have hle : d - r + 1 ≤ a := by omega
    apply h
    rw [hwEq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hle) u
  · apply Nat.not_even_iff_odd.mp
    intro he
    exact hu (even_iff_two_dvd.mp he)

/-- Among all `2^d` residues, at most `2^r` are divisible by
`2^(d-r+1)` when `r ≤ d`. -/
theorem exceptional_card_le {d r : ℕ} (hr : r ≤ d) :
    (univ.filter fun w : Fin (2 ^ d) => 2 ^ (d - r + 1) ∣ w.val).card ≤ 2 ^ r := by
  let D := 2 ^ (d - r + 1)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let f : Fin (2 ^ d) → Fin (2 ^ r) := fun w =>
    ⟨w.val / D, by
      apply (Nat.div_lt_iff_lt_mul hD).mpr
      calc
        w.val < 2 ^ d := w.isLt
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ r * D := by
          dsimp [D]
          rw [← pow_add]
          congr 1
          omega⟩
  calc
    (univ.filter fun w : Fin (2 ^ d) => 2 ^ (d - r + 1) ∣ w.val).card ≤
        (univ : Finset (Fin (2 ^ r))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro a ha
        exact mem_univ _
      · intro a ha b hb hab
        simp only [mem_coe, mem_filter] at ha hb
        have ha' : D ∣ a.val := ha.2
        have hb' : D ∣ b.val := hb.2
        have hf : a.val / D = b.val / D := congrArg Fin.val hab
        apply Fin.ext
        calc
          a.val = a.val / D * D := (Nat.div_mul_cancel ha').symm
          _ = b.val / D * D := by rw [hf]
          _ = b.val := Nat.div_mul_cancel hb'
    _ = 2 ^ r := by simp

/-- The exceptional weights have frequency at most `1 / 2^(d-r)`. -/
theorem exceptional_fraction_le {d r : ℕ} (hr : r ≤ d) :
    ((univ.filter fun w : Fin (2 ^ d) => 2 ^ (d - r + 1) ∣ w.val).card : ℚ) /
        (2 ^ d : ℚ) ≤ 1 / (2 ^ (d - r) : ℚ) := by
  have hcard := exceptional_card_le hr
  have hq : 2 ^ d = 2 ^ r * 2 ^ (d - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hqQ : (2 ^ d : ℚ) = (2 ^ r : ℚ) * (2 ^ (d - r) : ℚ) := by
    exact_mod_cast hq
  rw [hqQ]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    ((univ.filter fun w : Fin (2 ^ d) => 2 ^ (d - r + 1) ∣ w.val).card : ℚ) ≤
        (2 ^ r : ℚ) := by exact_mod_cast hcard
    _ = 1 / (2 ^ (d - r) : ℚ) * ((2 ^ r : ℚ) * (2 ^ (d - r) : ℚ)) := by
      field_simp

/-- The exceptional indicator has expectation equal to the exceptional frequency. -/
theorem expect_exceptional_indicator (d r : ℕ) :
    (𝔼 w : Fin (2 ^ d), if 2 ^ (d - r + 1) ∣ w.val then (1 : ℚ) else 0) =
      ((univ.filter fun w : Fin (2 ^ d) => 2 ^ (d - r + 1) ∣ w.val).card : ℚ) /
        (2 ^ d : ℚ) := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]


end CoordinateRestricted

/-! Eventual exponential domination for the live one-coordinate parameters. -/

namespace LiveOneCoordinate

open Filter
open scoped BigOperators Topology

/-- The polynomial numerator in the live one-coordinate estimate is eventually
smaller than the exponential denominator. -/
theorem eventually_live_numerator_lt_pow (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      32 * (n.sqrt / 2) * n ^ (2 * k + 4) < 2 ^ (n.sqrt / 2) := by
  let d : ℕ → ℕ := fun n => n.sqrt / 2
  let K := 2 * k + 4
  let C := 32 * 16 ^ K
  let deg := 2 * K + 1
  have hd_top : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    rw [eventually_atTop]
    refine ⟨(2 * b + 3) ^ 2, fun n hn => ?_⟩
    have h : 2 * b + 3 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
    dsimp only [d]
    omega
  have hn_le (n : ℕ) (hd : 1 ≤ d n) : n ≤ 16 * (d n) ^ 2 := by
    have hsqrt : n.sqrt ≤ 2 * d n + 1 := by
      dsimp only [d]
      omega
    calc
      n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
      _ ≤ (2 * d n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (4 * d n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * (d n) ^ 2 := by ring
  have hbase := tendsto_pow_const_div_const_pow_of_one_lt deg
    (by norm_num : (1 : ℝ) < 2)
  have hlim : Tendsto
      (fun x : ℕ => (C : ℝ) * (x : ℝ) ^ deg / (2 : ℝ) ^ x) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hbase.const_mul (C : ℝ)
  have hev : ∀ᶠ x : ℕ in atTop,
      (C : ℝ) * (x : ℝ) ^ deg / (2 : ℝ) ^ x < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hd_top.eventually hev, hd_top.eventually (eventually_ge_atTop 1)] with n hn hd
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d n := by positivity
  have hreal : (C : ℝ) * (d n : ℝ) ^ deg < (2 : ℝ) ^ d n :=
    (div_lt_one hpos).mp hn
  have hnat : C * (d n) ^ deg < 2 ^ d n := by
    exact_mod_cast hreal
  change 32 * d n * n ^ K < 2 ^ d n
  calc
    32 * d n * n ^ K ≤ 32 * d n * (16 * (d n) ^ 2) ^ K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hn_le n hd) K)
    _ = C * (d n) ^ deg := by
      dsimp only [C, deg]
      rw [mul_pow, ← pow_mul, pow_succ]
      ring
    _ < 2 ^ d n := hnat

/-- The live public-weight numerator is bounded by `32*d*n^(k+3)`. -/
theorem pow_min_clog_le {d n k : ℕ} (hd : 0 < d) (hn : 0 < n) :
    2 ^ (min d (Nat.clog 2 (16 * d * n ^ (k + 3)))) ≤ 32 * d * n ^ (k + 3) := by
  let r := min d (Nat.clog 2 (16 * d * n ^ (k + 3)))
  change 2 ^ r ≤ 32 * d * n ^ (k + 3)
  by_cases h : r = 0
  · rw [h, pow_zero]
    have hpos : 0 < 32 * d * n ^ (k + 3) := by positivity
    omega
  · have hlt : r - 1 < Nat.clog 2 (16 * d * n ^ (k + 3)) := by
      apply lt_of_lt_of_le (show r - 1 < r by omega)
      dsimp only [r]
      exact min_le_right _ _
    calc
      2 ^ r = 2 ^ (r - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ (16 * d * n ^ (k + 3)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_lt_of_lt_clog hlt).le
      _ = 32 * d * n ^ (k + 3) := by ring

/-- Under the live parameters, the exceptional-frequency bound is eventually
at most the requested polynomial reciprocal. -/
theorem eventually_live_reciprocal_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let d := n.sqrt / 2
      let r := min d (Nat.clog 2 (16 * d * n ^ (k + 3)))
      1 / (2 ^ (d - r) : ℚ) ≤ 1 / (n : ℚ) ^ (k + 1) := by
  filter_upwards [eventually_live_numerator_lt_pow k, eventually_ge_atTop 4] with n hnum hn
  intro d r
  have hd : 0 < d := by
    have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    dsimp only [d]
    omega
  have hr : r ≤ d := by
    dsimp only [r]
    exact min_le_left _ _
  have hp : 2 ^ r ≤ 32 * d * n ^ (k + 3) := by
    dsimp only [r]
    exact pow_min_clog_le hd (by omega)
  have hq : 2 ^ d = 2 ^ r * 2 ^ (d - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hfactor : 32 * d * n ^ (2 * k + 4) =
      (32 * d * n ^ (k + 3)) * n ^ (k + 1) := by
    rw [show 2 * k + 4 = (k + 3) + (k + 1) by omega, pow_add]
    ring
  have hchain : (32 * d * n ^ (k + 3)) * n ^ (k + 1) < 2 ^ r * 2 ^ (d - r) := by
    calc
      (32 * d * n ^ (k + 3)) * n ^ (k + 1) = 32 * d * n ^ (2 * k + 4) := hfactor.symm
      _ < 2 ^ d := hnum
      _ = 2 ^ r * 2 ^ (d - r) := hq
  have hplt : (32 * d * n ^ (k + 3)) * n ^ (k + 1) <
      (32 * d * n ^ (k + 3)) * 2 ^ (d - r) :=
    hchain.trans_le (Nat.mul_le_mul_right _ hp)
  have hnW : n ^ (k + 1) < 2 ^ (d - r) := Nat.lt_of_mul_lt_mul_left hplt
  have hnpos : 0 < n := by omega
  apply (one_div_le_one_div (by positivity : (0 : ℚ) < 2 ^ (d - r))
    (by positivity : (0 : ℚ) < (n : ℚ) ^ (k + 1))).mpr
  exact_mod_cast hnW.le


end LiveOneCoordinate

/-! Pointwise and uniform-weight forms of the restricted one-coordinate bound. -/

namespace CoordinatePointwise

open Finset
open scoped BigOperators
private lemma expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.card_prod, Fintype.sum_prod_type,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  push_cast
  ring

/-- A weight map compatible with a product equivalence has the uniform
exceptional frequency, independently of all other coordinates. -/
theorem expect_exceptional_eq_of_equiv {Z O : Type*} [Fintype Z] [Fintype O] [Nonempty O]
    {d r : ℕ} (wt : Z → Fin (2 ^ d)) (ε : Z ≃ Fin (2 ^ d) × O)
    (hwt : ∀ z, wt z = (ε z).1) :
    (𝔼 z, if 2 ^ (d - r + 1) ∣ (wt z).val then (1 : ℚ) else 0) =
      (𝔼 w : Fin (2 ^ d), if 2 ^ (d - r + 1) ∣ w.val then (1 : ℚ) else 0) := by
  let g : Fin (2 ^ d) × O → ℚ := fun x =>
    if 2 ^ (d - r + 1) ∣ x.1.val then (1 : ℚ) else 0
  have h := Fintype.expect_equiv ε
    (fun z => if 2 ^ (d - r + 1) ∣ (wt z).val then (1 : ℚ) else 0) g
    (by intro z; rw [hwt])
  rw [h]
  calc
    (𝔼 x : Fin (2 ^ d) × O, g x) = 𝔼 w : Fin (2 ^ d), 𝔼 _o : O, g (w, _o) :=
      expect_prod_type _
    _ = (𝔼 w : Fin (2 ^ d), if 2 ^ (d - r + 1) ∣ w.val then (1 : ℚ) else 0) := by
      apply expect_congr rfl
      intro w _
      dsimp only [g]
      exact Fintype.expect_const (ι := O)
        (if 2 ^ (d - r + 1) ∣ w.val then (1 : ℚ) else 0)


end CoordinatePointwise

/-! Uniformity of the parent reduction's actual input-derived public weight. -/

namespace InputWeight

open Finset
open scoped BigOperators

/-- The selected input index for one weight bit. -/
def selectedIndex {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (i : Fin (2 * d)) (j : Fin d) : Fin n :=
  ⟨2 * d + (i.val * d + j.val), BitWeight.selected_lt hbound i j⟩

/-- Selected indices are injective for each fixed public coordinate. -/
theorem selectedIndex_injective {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (i : Fin (2 * d)) : Function.Injective (selectedIndex hbound i) := by
  intro j₁ j₂ h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [selectedIndex] at hv
  omega

/-- All unselected input bits, with the coin type added separately later. -/
abbrev OtherBits {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n) (i : Fin (2 * d)) :=
  {j : Fin n // j ∉ Set.range (selectedIndex hbound i)} → Bool

/-- Split input bits into the selected weight bits and all remaining bits. -/
noncomputable def splitEquiv {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n) (i : Fin (2 * d)) :
    (Fin n → Bool) ≃ (Fin d → Bool) × OtherBits hbound i :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range (selectedIndex hbound i))
    (fun _ => Bool)).trans
    ((Equiv.arrowCongr
      (Equiv.ofInjective (selectedIndex hbound i) (selectedIndex_injective hbound i)).symm
      (Equiv.refl Bool)).prodCongr (Equiv.refl _))

/-- Encode the selected bits as a uniform finite public weight. -/
noncomputable def weightEquiv {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n) (i : Fin (2 * d)) :
    (Fin n → Bool) ≃ Fin (2 ^ d) × OtherBits hbound i :=
  (splitEquiv hbound i).trans ((BitWeight.bitsEquiv d).prodCongr (Equiv.refl _))

/-- The actual parent weight as a finite residue. -/
def inputWeightFin {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (z : Fin n → Bool) (i : Fin (2 * d)) : Fin (2 ^ d) :=
  ⟨BitWeight.inputWeight z i, by
    rw [BitWeight.inputWeight_eq_ofBits hbound]
    exact Nat.ofBits_lt_two_pow _⟩

/-- The first component of `weightEquiv` is the actual parent weight. -/
theorem weightEquiv_fst {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (z : Fin n → Bool) (i : Fin (2 * d)) :
    (weightEquiv hbound i z).1 = inputWeightFin hbound z i := by
  apply Fin.ext
  change Nat.ofBits (fun j => z (selectedIndex hbound i j)) = BitWeight.inputWeight z i
  rw [BitWeight.inputWeight_eq_ofBits hbound]
  rfl

/-- Add an arbitrary coin type without changing the uniform weight component. -/
noncomputable def weightEquivWithCoins {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (i : Fin (2 * d)) (C : Type*) :
    ((Fin n → Bool) × C) ≃ Fin (2 ^ d) × (OtherBits hbound i × C) :=
  ((weightEquiv hbound i).prodCongr (Equiv.refl C)).trans (Equiv.prodAssoc _ _ _)

/-- The coin-extended equivalence still has the actual weight as first component. -/
theorem weightEquivWithCoins_fst {n d : ℕ} (hbound : 2 * d + 2 * d * d ≤ n)
    (i : Fin (2 * d)) {C : Type*} (z : (Fin n → Bool) × C) :
    (weightEquivWithCoins hbound i C z).1 = inputWeightFin hbound z.1 i := by
  exact weightEquiv_fst hbound z.1 i


end InputWeight

/-! Eventual live-parameter gap bound for the actual input-derived weight. -/

namespace LiveInputWeight

open Filter
open scoped BigOperators

/-- The selected input indices are eventually in range for the live `d`. -/
theorem eventually_live_hbound :
    ∀ᶠ n : ℕ in atTop, let d := n.sqrt / 2; 2 * d + 2 * d * d ≤ n := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  intro d
  have hs2 : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hd : 1 ≤ d := by
    dsimp only [d]
    omega
  have hs : 2 * d ≤ n.sqrt := by
    dsimp only [d]
    omega
  have hpow := Nat.pow_le_pow_left hs 2
  have hsqrt := Nat.sqrt_le' n
  nlinarith

end LiveInputWeight

/-! A logarithmic upper boundary containing every high-interior position. -/

namespace HighInteriorThreshold

/-- Every position with `L < 2^j*n^k` is within the top
`Nat.clog 2 (16*d*n^k)` bits of its coordinate. -/
theorem high_imp_sub_clog {d j n k : ℕ} (hd : 0 < d) (hj : j ≤ d)
    (h : 2 ^ d / (16 * d) + 1 < 2 ^ j * n ^ k) :
    d - j < Nat.clog 2 (16 * d * n ^ k) := by
  have h16 : 0 < 16 * d := by positivity
  have hdiv : 2 ^ d / (16 * d) < 2 ^ j * n ^ k := by omega
  have hpow : 2 ^ d = 2 ^ j * 2 ^ (d - j) := by
    calc
      2 ^ d = 2 ^ ((d - j) + j) := by congr 1; omega
      _ = 2 ^ (d - j) * 2 ^ j := pow_add _ _ _
      _ = 2 ^ j * 2 ^ (d - j) := Nat.mul_comm _ _
  have hmul : 2 ^ j * 2 ^ (d - j) < 2 ^ j * (n ^ k * (16 * d)) := by
    calc
      2 ^ j * 2 ^ (d - j) = 2 ^ d := hpow.symm
      _ < (2 ^ j * n ^ k) * (16 * d) := (Nat.div_lt_iff_lt_mul h16).mp hdiv
      _ = 2 ^ j * (n ^ k * (16 * d)) := by ring
  have hsub : 2 ^ (d - j) < 16 * d * n ^ k := by
    have hcancel := Nat.lt_of_mul_lt_mul_left hmul
    simpa only [Nat.mul_comm] using hcancel
  by_contra! hle
  have hclog := Nat.le_pow_clog (b := 2) (by norm_num) (16 * d * n ^ k)
  have hpowle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
  exact (not_le_of_gt hsub) (hclog.trans hpowle)

end HighInteriorThreshold

/-! Secret-shift pairing for high interior positions in coordinate zero. -/

namespace NoisyFirstHigh

open Finset Turing
open NoisyBoundary
open NoisyInterior
open scoped BigOperators

/-- Any reindexing with complementary paired scores has average one half. -/
theorem expect_eq_half_of_pair {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℚ) (τ : α ≃ α) (hpair : ∀ x, F x + F (τ x) = 1) :
    (𝔼 x, F x) = 1 / 2 := by
  have hτ := Fintype.expect_equiv τ (fun x => F (τ x)) F (fun _ => rfl)
  have htotal : (𝔼 x, F x) + (𝔼 x, F x) = 1 := by
    calc
      (𝔼 x, F x) + (𝔼 x, F x) = (𝔼 x, F x) + (𝔼 x, F (τ x)) := by rw [hτ]
      _ = (𝔼 x, (F x + F (τ x))) := by rw [Finset.expect_add_distrib]
      _ = (𝔼 _x : α, (1 : ℚ)) := by
        apply expect_congr rfl
        intro x _
        exact hpair x
      _ = 1 := Fintype.expect_const _
  linarith

/-- Adding `2^j` in `ZMod (2^d)` flips bit `j`. -/
lemma zmod_add_pow_testBit {d j : ℕ} (hj : j < d) (z : ZMod (2 ^ d)) :
    (z + (2 ^ j : ZMod (2 ^ d))).val.testBit j = !(z.val.testBit j) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (H2Compat.zmod_add_pow_testBit hj z).1

/-- Adding `2^j` in `ZMod (2^d)` preserves every lower bit. -/
lemma zmod_add_pow_testBit_of_lt {d j t : ℕ} (hj : j < d) (ht : t < j)
    (z : ZMod (2 ^ d)) :
    (z + (2 ^ j : ZMod (2 ^ d))).val.testBit t = z.val.testBit t := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (H2Compat.zmod_add_pow_testBit hj z).2 t ht

/-- Coordinate zero as a finite index. -/
def firstCoord {d : ℕ} (hd : 0 < d) : Fin (2 * d) := ⟨0, by omega⟩

/-- The prefix before bit `j` of coordinate zero depends only on that coordinate. -/
lemma pack_take_first_eq {d j : ℕ} [NeZero (2 ^ d)] (hd : 0 < d) (hj : j < d)
    (b b' : Fin (2 * d) → ZMod (2 ^ d))
    (hlow : ∀ t : ℕ, t < j →
      (b (firstCoord hd)).val.testBit t = (b' (firstCoord hd)).val.testBit t) :
    (pack d b).take j = (pack d b').take j := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < j
  · rw [List.getElem?_take, List.getElem?_take, if_pos hk, if_pos hk]
    have hkL : k < 2 * d * d := by
      calc
        k < d := hk.trans hj
        _ = d * 1 := (mul_one d).symm
        _ ≤ d * (2 * d) := Nat.mul_le_mul_left d (by omega)
        _ = 2 * d * d := by ring
    rw [pack_eq_ofFn_packEquiv b, pack_eq_ofFn_packEquiv b',
      List.getElem?_eq_getElem (by simpa using hkL),
      List.getElem?_eq_getElem (by simpa using hkL)]
    simp only [List.getElem_ofFn]
    congr 1
    let x : Fin (2 * d * d) := ⟨k, hkL⟩
    change NoisyNextBitProofs.packEquiv d b x = NoisyNextBitProofs.packEquiv d b' x
    rw [NoisyNextBitProofs.packEquiv_apply, NoisyNextBitProofs.packEquiv_apply]
    have hkd : k / d = 0 := Nat.div_eq_of_lt (hk.trans hj)
    have hkm : k % d = k := Nat.mod_eq_of_lt (hk.trans hj)
    have hcoord : (finProdFinEquiv.symm x).1 = firstCoord hd := by
      apply Fin.ext
      change k / d = 0
      exact hkd
    have hbit : (finProdFinEquiv.symm x).2.val = k := by
      change k % d = k
      exact hkm
    rw [hcoord, hbit]
    exact hlow k hk
  · simp [hk]

/-- A factored nonexceptional weight gives a secret reindexing with complementary
first-coordinate scores. -/
theorem exists_secret_pair {d j a u : ℕ} [NeZero (2 ^ d)] (hd : 0 < d)
    (hj : j < d) (ha : a ≤ j) (hu : Odd u) (wt : Fin (2 * d) → ℕ)
    (hwt : wt (firstCoord hd) = 2 ^ a * u) (test : List Bool → Bool)
    (e : Offset d) (v : Fin (2 * d * d) → Bool) :
    ∃ τ : ZMod (2 ^ d) ≃ ZMod (2 ^ d), ∀ s,
      scoreAt d wt s test (firstCoord hd) j e v +
        scoreAt d wt (τ s) test (firstCoord hd) j e v = 1 := by
  let huunit : IsUnit (u : ZMod (2 ^ d)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hu.coprime_two_right.pow_right _)
  let Δ : ZMod (2 ^ d) := (2 ^ (j - a) : ℕ) * (↑(huunit.unit⁻¹) : ZMod (2 ^ d))
  let τ := Equiv.addRight Δ
  refine ⟨τ, fun s => ?_⟩
  have hunit : (↑(huunit.unit⁻¹) : ZMod (2 ^ d)) * (u : ZMod (2 ^ d)) = 1 := by
    calc
      (↑(huunit.unit⁻¹) : ZMod (2 ^ d)) * (u : ZMod (2 ^ d)) =
          (↑(huunit.unit⁻¹) : ZMod (2 ^ d)) * (↑huunit.unit : ZMod (2 ^ d)) :=
        congrArg (fun z : ZMod (2 ^ d) => (↑(huunit.unit⁻¹) : ZMod (2 ^ d)) * z)
          huunit.unit_spec.symm
      _ = 1 := by simp
  have hpow : (2 ^ (j - a) : ZMod (2 ^ d)) * (2 ^ a : ZMod (2 ^ d)) =
      (2 ^ j : ZMod (2 ^ d)) := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have hΔ : Δ * (wt (firstCoord hd) : ZMod (2 ^ d)) = (2 ^ j : ZMod (2 ^ d)) := by
    rw [hwt]
    dsimp only [Δ]
    push_cast
    calc
      (2 ^ (j - a) : ZMod (2 ^ d)) * (↑(huunit.unit⁻¹) : ZMod (2 ^ d)) *
          ((2 ^ a : ZMod (2 ^ d)) * (u : ZMod (2 ^ d))) =
          ((2 ^ (j - a) : ZMod (2 ^ d)) * (2 ^ a : ZMod (2 ^ d))) *
            ((↑(huunit.unit⁻¹) : ZMod (2 ^ d)) * (u : ZMod (2 ^ d))) := by ring
      _ = (2 ^ j : ZMod (2 ^ d)) := by rw [hpow, hunit, mul_one]
  let b := coords d wt s e
  let b' := coords d wt (τ s) e
  have hcoord : b' (firstCoord hd) = b (firstCoord hd) + (2 ^ j : ZMod (2 ^ d)) := by
    dsimp only [b, b', coords, τ, Equiv.addRight, Equiv.coe_fn_mk]
    calc
      (s + Δ) * (wt (firstCoord hd) : ZMod (2 ^ d)) + (e (firstCoord hd)).val =
          (s * (wt (firstCoord hd) : ZMod (2 ^ d)) + (e (firstCoord hd)).val) +
            Δ * (wt (firstCoord hd) : ZMod (2 ^ d)) := by ring
      _ = _ := by rw [hΔ]
  have hlow : ∀ t : ℕ, t < j →
      (b (firstCoord hd)).val.testBit t = (b' (firstCoord hd)).val.testBit t := by
    intro t ht
    rw [hcoord]
    exact (zmod_add_pow_testBit_of_lt hj ht _).symm
  have hprefix : (pack d b).take j = (pack d b').take j :=
    pack_take_first_eq hd hj b b' hlow
  have hbit : (pack d b')[j]?.getD false = !((pack d b)[j]?.getD false) := by
    have hb := pack_getElem_interior b (firstCoord hd) ⟨j, hj⟩
    have hb' := pack_getElem_interior b' (firstCoord hd) ⟨j, hj⟩
    have hi : (firstCoord hd).val * d + j = j := by simp [firstCoord]
    rw [hi] at hb hb'
    rw [hb, hb', hcoord]
    exact zmod_add_pow_testBit hj _
  let i := (firstCoord hd).val * d + j
  have hi : i = j := by simp [i, firstCoord]
  have hprefix' : (pack d b).take i = (pack d b').take i := by
    rw [hi]
    exact hprefix
  have hbit' : (pack d b')[i]?.getD false = !((pack d b)[i]?.getD false) := by
    rw [hi]
    exact hbit
  let trial := List.ofFn v
  let win := test ((pack d b).take i ++ trial.drop i)
  let win' := test ((pack d b').take i ++ trial.drop i)
  have hwin : win' = win := by
    dsimp only [win', win]
    rw [hprefix']
  unfold scoreAt
  change (if (win == (trial[i]?.getD false == (pack d b)[i]?.getD false))
      then (1 : ℚ) else 0) +
    (if (win' == (trial[i]?.getD false == (pack d b')[i]?.getD false))
      then (1 : ℚ) else 0) = 1
  simp only [hwin, hbit']
  exact score_pair _ _ _

/-- At coordinate zero, every nonexceptional weight has exact secret-average one half. -/
theorem expect_secret_first_eq_half {d j : ℕ} [NeZero (2 ^ d)] (hd : 0 < d)
    (hj : j < d) (wt : Fin (2 * d) → ℕ) (test : List Bool → Bool)
    (e : Offset d) (v : Fin (2 * d * d) → Bool)
    (hexc : ¬2 ^ (j + 1) ∣ wt (firstCoord hd)) :
    (𝔼 s : ZMod (2 ^ d), scoreAt d wt s test (firstCoord hd) j e v) = 1 / 2 := by
  have hidx : d - (d - j) + 1 = j + 1 := by omega
  have hnd : ¬2 ^ (d - (d - j) + 1) ∣ wt (firstCoord hd) := by
    rw [hidx]
    exact hexc
  obtain ⟨a, u, ha, hu, hw⟩ := CoordinateRestricted.exists_odd_factor_of_not_dvd
    (d := d) (r := d - j) (w := wt (firstCoord hd)) (by omega) hnd
  obtain ⟨τ, hτ⟩ := exists_secret_pair hd hj (by omega) hu wt hw test e v
  exact expect_eq_half_of_pair _ τ hτ

/-- The complete first-coordinate average is bounded by one half plus half the
exceptional-weight frequency. -/
theorem expect_first_le_exceptional {Z : Type*} [Fintype Z] [Nonempty Z]
    {d j : ℕ} [NeZero (2 ^ d)] (hd : 0 < d) (hj : j < d)
    (wt : Z → Fin (2 * d) → ℕ) (w : Z → Fin (2 ^ d))
    (hwt : ∀ z, wt z (firstCoord hd) = (w z).val) (test : Z → List Bool → Bool) :
    (𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
      𝔼 v : Fin (2 * d * d) → Bool,
        scoreAt d (wt z) s (test z) (firstCoord hd) j e v) ≤
      1 / 2 + 1 / 2 * (𝔼 z : Z,
        if 2 ^ (j + 1) ∣ (w z).val then (1 : ℚ) else 0) := by
  let I : Z → ℚ := fun z => if 2 ^ (j + 1) ∣ (w z).val then 1 else 0
  let B : Z → ℚ := fun z => (1 + I z) / 2
  have hpoint (z : Z) :
      (𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool,
        scoreAt d (wt z) s (test z) (firstCoord hd) j e v) ≤ B z := by
    by_cases hexc : 2 ^ (j + 1) ∣ (w z).val
    · calc
        (𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool,
          scoreAt d (wt z) s (test z) (firstCoord hd) j e v) ≤
            (𝔼 _s : ZMod (2 ^ d), 𝔼 _e : Offset d,
              𝔼 _v : Fin (2 * d * d) → Bool, (1 : ℚ)) := by
          apply expect_le_expect
          intro s _
          apply expect_le_expect
          intro e _
          apply expect_le_expect
          intro v _
          exact scoreAt_le_one (wt z) s (test z) (firstCoord hd) j e v
        _ = B z := by
          rw [Fintype.expect_const, Fintype.expect_const, Fintype.expect_const]
          simp [B, I, hexc]
    · have hswap :
          (𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool,
            scoreAt d (wt z) s (test z) (firstCoord hd) j e v) =
          𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool, 𝔼 s : ZMod (2 ^ d),
            scoreAt d (wt z) s (test z) (firstCoord hd) j e v := by
        rw [Finset.expect_comm]
        apply expect_congr rfl
        intro e _
        rw [Finset.expect_comm]
      rw [hswap]
      have heq :
          (𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool, 𝔼 s : ZMod (2 ^ d),
            scoreAt d (wt z) s (test z) (firstCoord hd) j e v) = (1 / 2 : ℚ) := by
        calc
          (𝔼 e : Offset d, 𝔼 v : Fin (2 * d * d) → Bool, 𝔼 s : ZMod (2 ^ d),
            scoreAt d (wt z) s (test z) (firstCoord hd) j e v) =
              (𝔼 _e : Offset d, 𝔼 _v : Fin (2 * d * d) → Bool, (1 / 2 : ℚ)) := by
            apply expect_congr rfl
            intro e _
            apply expect_congr rfl
            intro v _
            apply expect_secret_first_eq_half hd hj (wt z) (test z) e v
            rwa [hwt]
          _ = 1 / 2 := by rw [Fintype.expect_const, Fintype.expect_const]
      have hB : B z = 1 / 2 := by simp [B, I, hexc]
      rw [heq, hB]
  calc
    (𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
      𝔼 v : Fin (2 * d * d) → Bool,
        scoreAt d (wt z) s (test z) (firstCoord hd) j e v) ≤ (𝔼 z : Z, B z) := by
      apply expect_le_expect
      intro z _
      exact hpoint z
    _ = (𝔼 z : Z, (1 + I z)) / 2 := by rw [Finset.expect_div]
    _ = (1 + (𝔼 z : Z, I z)) / 2 := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
    _ = 1 / 2 + 1 / 2 * (𝔼 z : Z, I z) := by ring
    _ = 1 / 2 + 1 / 2 * (𝔼 z : Z,
        if 2 ^ (j + 1) ∣ (w z).val then (1 : ℚ) else 0) := by rfl

/-- The actual input-derived first weight has exceptional frequency at most
`1 / 2^j`, independently of all other input bits and coins. -/
theorem expect_actual_first_le {n d j : ℕ} [NeZero (2 ^ d)] (hd : 0 < d)
    (hj : j < d) (hbound : 2 * d + 2 * d * d ≤ n)
    {C : Type*} [Fintype C] [Nonempty C]
    (test : ((Fin n → Bool) × C) → List Bool → Bool) :
    (𝔼 z : (Fin n → Bool) × C, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
      𝔼 v : Fin (2 * d * d) → Bool,
        scoreAt d (fun i => BitWeight.inputWeight z.1 i) s (test z)
          (firstCoord hd) j e v) ≤
      1 / 2 + 1 / 2 * (1 / (2 ^ j : ℚ)) := by
  let w : (Fin n → Bool) × C → Fin (2 ^ d) := fun z =>
    InputWeight.inputWeightFin hbound z.1 (firstCoord hd)
  let ε := InputWeight.weightEquivWithCoins hbound (firstCoord hd) C
  have hwt : ∀ z, (fun i => BitWeight.inputWeight z.1 i) (firstCoord hd) = (w z).val :=
    fun _ => rfl
  have hε : ∀ z, w z = (ε z).1 := by
    intro z
    exact (InputWeight.weightEquivWithCoins_fst hbound (firstCoord hd) z).symm
  have hidx : d - (d - j) + 1 = j + 1 := by omega
  have hsub : d - (d - j) = j := by omega
  have hfreq :
      (𝔼 z : (Fin n → Bool) × C,
        if 2 ^ (j + 1) ∣ (w z).val then (1 : ℚ) else 0) =
      𝔼 q : Fin (2 ^ d), if 2 ^ (j + 1) ∣ q.val then (1 : ℚ) else 0 := by
    have h := CoordinatePointwise.expect_exceptional_eq_of_equiv
      (d := d) (r := d - j) w ε hε
    simpa only [hidx] using h
  have huniform :
      (𝔼 q : Fin (2 ^ d), if 2 ^ (j + 1) ∣ q.val then (1 : ℚ) else 0) ≤
        1 / (2 ^ j : ℚ) := by
    have hcard := CoordinateRestricted.expect_exceptional_indicator d (d - j)
    have hfrac := CoordinateRestricted.exceptional_fraction_le
      (d := d) (r := d - j) (by omega)
    rw [hidx] at hcard
    rw [hsub] at hfrac
    rw [hcard]
    exact hfrac
  calc
    (𝔼 z : (Fin n → Bool) × C, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
      𝔼 v : Fin (2 * d * d) → Bool,
        scoreAt d (fun i => BitWeight.inputWeight z.1 i) s (test z)
          (firstCoord hd) j e v) ≤
        1 / 2 + 1 / 2 * (𝔼 z : (Fin n → Bool) × C,
          if 2 ^ (j + 1) ∣ (w z).val then (1 : ℚ) else 0) :=
      expect_first_le_exceptional hd hj _ w hwt test
    _ = 1 / 2 + 1 / 2 * (𝔼 q : Fin (2 ^ d),
        if 2 ^ (j + 1) ∣ q.val then (1 : ℚ) else 0) := by rw [hfreq]
    _ ≤ 1 / 2 + 1 / 2 * (1 / (2 ^ j : ℚ)) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left huniform (show (0 : ℚ) ≤ 1 / 2 by norm_num)) _

/-- Under the exact live parameters, every high first-coordinate position has
polynomially small prediction advantage. -/
theorem eventually_actual_first_high_le (k : ℕ) {C : ℕ → Type*}
    [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    (test : ∀ n, ((Fin n → Bool) × C n) → List Bool → Bool) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let d := n.sqrt / 2
      let L := 2 ^ d / (16 * d) + 1
      ∀ l : Fin (2 * d), l.val = 0 → ∀ j : Fin d, ¬2 ^ j.val * n ^ k ≤ L →
        (𝔼 z : (Fin n → Bool) × C n, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
          𝔼 v : Fin (2 * d * d) → Bool,
            scoreAt d (fun i => BitWeight.inputWeight z.1 i) s (test n z)
              l j.val e v) ≤
          1 / 2 + 1 / (n : ℚ) ^ k := by
  filter_upwards [LiveInputWeight.eventually_live_hbound,
    LiveOneCoordinate.eventually_live_reciprocal_le k, Filter.eventually_ge_atTop 4]
    with n hbound hrec hn
  intro d L l hl j hhigh
  have hd : 0 < d := by
    have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    dsimp only [d]
    omega
  have hhigh' : 2 ^ d / (16 * d) + 1 < 2 ^ j.val * n ^ k := by omega
  have hthreshold := HighInteriorThreshold.high_imp_sub_clog hd j.isLt.le hhigh'
  let r := min d (Nat.clog 2 (16 * d * n ^ (k + 3)))
  have hmn : 16 * d * n ^ k ≤ 16 * d * n ^ (k + 3) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hclog : Nat.clog 2 (16 * d * n ^ k) ≤ Nat.clog 2 (16 * d * n ^ (k + 3)) :=
    Nat.clog_mono (by norm_num) (by rfl) hmn
  have hdr : d - j.val ≤ r := by
    dsimp only [r]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have hr : r ≤ d := by
    dsimp only [r]
    exact min_le_left _ _
  have hpow : 2 ^ (d - r) ≤ 2 ^ j.val :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  change 1 / (2 ^ (d - r) : ℚ) ≤ 1 / (n : ℚ) ^ (k + 1) at hrec
  have hpowQ : 1 / (2 ^ j.val : ℚ) ≤ 1 / (2 ^ (d - r) : ℚ) := by
    apply (one_div_le_one_div (by positivity) (by positivity)).mpr
    exact_mod_cast hpow
  have hrec' : 1 / (2 ^ j.val : ℚ) ≤ 1 / (n : ℚ) ^ (k + 1) := hpowQ.trans hrec
  have hns : 1 / (n : ℚ) ^ (k + 1) ≤ 1 / (n : ℚ) ^ k := by
    apply (one_div_le_one_div (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.pow_le_pow_right (show 0 < n by omega) (show k ≤ k + 1 by omega)
  have hhalf : 1 / 2 * (1 / (2 ^ j.val : ℚ)) ≤ 1 / (n : ℚ) ^ k := by
    calc
      1 / 2 * (1 / (2 ^ j.val : ℚ)) ≤ 1 / 2 * (1 / (n : ℚ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hrec' (by norm_num)
      _ ≤ 1 / 2 * (1 / (n : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_left hns (by norm_num)
      _ ≤ 1 / (n : ℚ) ^ k := by
        have : 0 ≤ 1 / (n : ℚ) ^ k := by positivity
        linarith
  have hfinite := expect_actual_first_le (n := n) (d := d) (j := j.val) hd j.isLt hbound
    (test n)
  have hfirst : l = firstCoord hd := by
    apply Fin.ext
    simpa only [firstCoord, Fin.val_mk] using hl
  rw [hfirst]
  exact hfinite.trans (add_le_add_right hhalf (1 / 2))

/-- Registered high-interior H3 restricted by a predicate on the coordinate. -/
def HighInteriorWhere (p : ℕ → Prop) : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let L := 2 ^ d / (16 * d) + 1
      ∀ i < 2 * d * d, ∀ l : Fin (2 * d), ∀ j : Fin d,
        i = l.val * d + j.val → p l.val → ¬2 ^ j.val * n ^ k ≤ L →
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2 * d)
        let wt := fun i : Fin (2 * d) =>
          ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
        𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (2 * d) → Fin (2 ^ d / (16 * d) + 1)),
          let b := fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d =>
            (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2 * d * d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0)
          ≤ 1 / 2 + 1 / (n : ℚ) ^ k

/-- The high-interior obligation at coordinate zero. -/
abbrev FirstHighInteriorH3 := HighInteriorWhere (fun l => l = 0)

/-- The complementary high-interior obligation at positive coordinates. -/
abbrev PositiveHighInteriorH3 := HighInteriorWhere (fun l => 0 < l)

/-- Coordinate zero satisfies its exact registered high-interior restriction. -/
theorem firstHighInterior_H3 : FirstHighInteriorH3 := by
  intro test coins _timed k
  let C : ℕ → Type := fun n => Fin (coins.eval n) → Bool
  let test' : ∀ n, ((Fin n → Bool) × C n) → List Bool → Bool := fun n z xs =>
    test (n, List.ofFn z.1, List.ofFn z.2, xs)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_actual_first_high_le k (C := C) test')
  refine ⟨N, ?_⟩
  intro n hn d L i _hi l j hij hl hhigh
  subst i
  have h := hN n hn l hl j hhigh
  let Z := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let wt : Z → Fin (2 * d) → ℕ := fun z =>
    let x := List.ofFn z.1
    let a := x.drop (2 * d)
    fun i => ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
  let f : Z → List Bool → Bool := fun z xs =>
    test (n, List.ofFn z.1, List.ofFn z.2, xs)
  change (𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 e : Offset d,
    𝔼 u : Fin (2 * d * d) → Bool,
      scoreAt d (wt z) s (f z) l j.val e u) ≤ _
  simpa only [Z, C, test', wt, f, BitWeight.inputWeight] using h


end NoisyFirstHigh

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1.H2 := by
  exact NoisyFirstHigh.firstHighInterior_H3
