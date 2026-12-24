import FormalConjectures.GreensOpenProblems.«32»
import Mathlib

/-!
# Green 32: Reduction in the logarithmic regime

Credit: @bigdegenenergy.
-/

open Asymptotics Filter
open scoped Pointwise

namespace OMA.R_Green32_green_32_variants_log_regime_R2

/-- Two disjoint progressions with a common unit difference leave a gap of at least
half the complement size, rounded down, after dilation. Zero lengths are allowed.
For prime `p`, unit differences are exactly the nonzero differences. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p),
    (∃ (d : (ZMod p)ˣ) (a b : ZMod p) (m n : ℕ), m ≤ p ∧ n ≤ p ∧
      Disjoint ((Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)))
        ((Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))) ∧
      A = (Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)) ∪
        (Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))) →
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) ((p - A.card) / 2)

/-- The open remainder consists of log-size sets with no such representation. -/
def H2 : Prop :=
  ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p => 10 * Real.log p) →
    ∀ᶠ p in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = ⌊ω p⌋₊ →
      (¬ ∃ (d : (ZMod p)ˣ) (a b : ZMod p) (m n : ℕ), m ≤ p ∧ n ≤ p ∧
        Disjoint ((Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)))
          ((Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))) ∧
        A = (Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)) ∪
          (Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))) →
      ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) ⌊100 * (p : ℝ) / ω p⌋₊

/-- A start of a length-`t+1` interval is bad only if it lies in one of the two
intervals obtained by extending the occupied intervals `t` steps backwards. -/
lemma gap_two_intervals {p : ℕ} [NeZero p] (a b : ZMod p) (m n t : ℕ)
    (h : m + n + 2 * t < p) :
    Green32.HasGap ((Finset.range m).image (fun j : ℕ => a + (j : ZMod p)) ∪
      (Finset.range n).image (fun j : ℕ => b + (j : ZMod p))) (t + 1) := by
  let bad (s : ZMod p) (k : ℕ) :=
    (Finset.range (k + t)).image (fun j : ℕ => s - (t : ZMod p) + (j : ZMod p))
  have hbad (s : ZMod p) (k : ℕ) : (bad s k).card ≤ k + t := by
    simpa [bad] using
      (Finset.card_image_le (s := Finset.range (k + t))
        (f := fun j : ℕ => s - (t : ZMod p) + (j : ZMod p)))
  have hc : (bad a m ∪ bad b n).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have hu := Finset.card_union_le (bad a m) (bad b n)
    have ha := hbad a m
    have hb := hbad b n
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨x, fun i hi hmem => hx ?_⟩
  have cover (s : ZMod p) (k : ℕ)
      (hs : x + (i : ZMod p) ∈ (Finset.range k).image (fun j : ℕ => s + (j : ZMod p))) :
      x ∈ bad s k := by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hs
    have hj' := Finset.mem_range.mp hj
    have hnat : t + j - i + i = t + j := by omega
    have hz : ((t + j - i : ℕ) : ZMod p) + (i : ZMod p) = (t : ZMod p) + (j : ZMod p) := by
      simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod p)) hnat
    apply Finset.mem_image.mpr
    refine ⟨t + j - i, Finset.mem_range.mpr (by omega), ?_⟩
    exact add_right_cancel (show
        s - (t : ZMod p) + ((t + j - i : ℕ) : ZMod p) + (i : ZMod p) = x + (i : ZMod p) from
      calc
        _ = s + (j : ZMod p) := by rw [add_assoc, hz]; abel
        _ = _ := heq)
  rcases Finset.mem_union.mp hmem with ha | hb
  · exact Finset.mem_union_left _ (cover a m ha)
  · exact Finset.mem_union_right _ (cover b n hb)

lemma structured_gap : H1 := by
  intro p hp A hA
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d, a, b, m, n, hm, hn, hd, rfl⟩ := hA
  have hcard (s : ZMod p) (k : ℕ) (hk : k ≤ p) :
      ((Finset.range k).image (fun j : ℕ => s + d • (j : ZMod p))).card = k := by
    calc
      _ = (Finset.range k).card := by
        apply Finset.card_image_of_injOn
        intro i hi j hj hij
        change s + d • (i : ZMod p) = s + d • (j : ZMod p) at hij
        have heq := congrArg (fun z : ZMod p => d⁻¹ • z) (add_left_cancel hij)
        have hc : (i : ZMod p) = (j : ZMod p) := by simpa [smul_smul] using heq
        have hi' : i < p := (Finset.mem_range.mp hi).trans_le hk
        have hj' : j < p := (Finset.mem_range.mp hj).trans_le hk
        simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val hc
      _ = k := Finset.card_range k
  have hstraight (s : ZMod p) (k : ℕ) :
      d⁻¹ • (Finset.range k).image (fun j : ℕ => s + d • (j : ZMod p)) =
        (Finset.range k).image (fun j : ℕ => d⁻¹ • s + (j : ZMod p)) := by
    rw [← Finset.image_smul, Finset.image_image]
    simp [Function.comp_def, smul_add, smul_smul]
  refine ⟨d⁻¹, ?_⟩
  rw [Finset.card_union_of_disjoint hd, hcard a m hm, hcard b n hn,
    Finset.smul_finset_union, hstraight a m, hstraight b n]
  cases hL : (p - (m + n)) / 2 with
  | zero => exact Green32.hasGap_zero _
  | succ t =>
    exact gap_two_intervals (d⁻¹ • a) (d⁻¹ • b) m n t (by omega)

private lemma eventual_size_bounds {ω : ℕ → ℝ}
    (h : ω ~[atTop] (fun p => 10 * Real.log p)) :
    ∀ᶠ p in atTop, 400 < ω p ∧ 2 * ω p ≤ (p : ℝ) := by
  have hn : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun p : ℕ => 10 * Real.log p) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 10)).2
      (Real.tendsto_log_atTop.comp hn)
  have hsmall : ω =o[atTop] (fun p : ℕ => (p : ℝ)) :=
    h.trans_isLittleO ((Real.isLittleO_log_id_atTop.comp_tendsto hn).const_mul_left 10)
  filter_upwards [(h.symm.tendsto_atTop hlog).eventually_gt_atTop 400,
    isLittleO_iff_nat_mul_le.mp hsmall 2] with p hp hb
  have hpos : 0 < ω p := by linarith
  simpa only [Nat.cast_ofNat, Real.norm_eq_abs, abs_of_pos hpos,
    abs_of_nonneg (show (0 : ℝ) ≤ p from Nat.cast_nonneg p)] using And.intro hp hb

/-- Eventually the requested length is at most a quarter of the modulus, while
at least half of the residues are outside the set. -/
private lemma requested_le_half_complement {p k : ℕ} {w : ℝ}
    (hw : 400 < w) (hs : 2 * w ≤ (p : ℝ)) (hk : k = ⌊w⌋₊) :
    ⌊100 * (p : ℝ) / w⌋₊ ≤ (p - k) / 2 := by
  have hw0 : 0 < w := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hreq : 100 * (p : ℝ) / w ≤ (p : ℝ) / 4 := by
    apply (div_le_iff₀ hw0).2
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) / 4 by positivity) (show 0 ≤ w - 400 by linarith)]
  have hfloor := Nat.floor_le (show 0 ≤ 100 * (p : ℝ) / w by positivity)
  have hk' : (k : ℝ) ≤ w := hk ▸ Nat.floor_le hw0.le
  have hsum : (2 * (⌊100 * (p : ℝ) / w⌋₊ : ℕ) + k : ℕ) ≤ p := by
    exact_mod_cast (show (2 : ℝ) * (⌊100 * (p : ℝ) / w⌋₊ : ℕ) + k ≤ (p : ℝ) by linarith)
  omega

theorem main : H1 → H2 → type_of% @Green32.green_32.variants.log_regime := by
  intro hStructured hOther ω hω
  unfold Green32.HasLargeGapDilate
  filter_upwards [eventual_size_bounds hω, hOther ω hω] with p hb hother
  intro hp
  refine ⟨by linarith [hb.1], by linarith [hb.1, hb.2], ?_⟩
  intro A hA
  classical
  by_cases hs : ∃ (d : (ZMod p)ˣ) (a b : ZMod p) (m n : ℕ), m ≤ p ∧ n ≤ p ∧
      Disjoint ((Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)))
        ((Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))) ∧
      A = (Finset.range m).image (fun i : ℕ => a + d • (i : ZMod p)) ∪
        (Finset.range n).image (fun i : ℕ => b + d • (i : ZMod p))
  · obtain ⟨c, x, hx⟩ := hStructured p hp A hs
    have hle := requested_le_half_complement hb.1 hb.2 hA
    exact ⟨c, x, fun i hi => hx i (hi.trans_le hle)⟩
  · exact hother hp A hA hs

end OMA.R_Green32_green_32_variants_log_regime_R2
