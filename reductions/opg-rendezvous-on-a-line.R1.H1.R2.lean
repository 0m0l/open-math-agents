import OMAReductions.R_opg_rendezvous_on_a_line_R1
import Mathlib

/-!
# A strict lower bound from the Alpern–Du–Han–Leone certificate

Original mathematical disproof by Steve Alpern, Donglei Du, Qiaoming Han and
Pierre Leone, The exact value of the symmetric rendezvous on the line, v2,
Appendices A and B, 11 December 2026.
https://github.com/Duke1968/rendezvous-line-verification/releases/tag/v2.0.0
Lean formalization of this reduction only by @wuwenhao2002 with Codex.

The conclusion below is stronger than the requested lower-bound step.
The directed estimate, the passage from continuous laws to a finite private
action comparison, and the concrete finite witness are separate open inputs.
No external checker output is used as a Lean proof.
-/

namespace OMA.R_opg_rendezvous_on_a_line_R1_H1_R2
open MeasureTheory OMA.S_opg_rendezvous_on_a_line
open scoped ENNReal NNReal

/-- Directed continuation at separation two. Averaging over the two orders
amounts to using identical signs, both positive or both negative. -/
def H1 : Prop :=
  let _ : MeasurableSpace Route := borel Route
  ∀ μ : Measure Route, IsProbabilityMeasure μ →
    ENNReal.ofReal (233578988027236997861305243 / 54975371673600000000000000) ≤
      ∫⁻ z : Route × Route, (firstHit 1 1 z.1 z.2 + firstHit (-1) (-1) z.1 z.2) / 2 ∂(μ.prod μ)

/-- Grid comparison before completing any squares. A label fixes its first
l moves. The next bit is still in the 22-letter test word. U and V price
the two required signs. The test includes the two ordered wrong-move costs. -/
def H2 : Prop :=
  let _ : MeasurableSpace Route := borel Route
  let I := Fin 14859
  let W := Fin 22 → Bool
  ∀ D : ℝ, 1 < D → D ≤ 17 / 4 →
  (∀ ν : Measure Route, IsProbabilityMeasure ν → ENNReal.ofReal D ≤
    ∫⁻ z : Route × Route, (firstHit 1 1 z.1 z.2 + firstHit (-1) (-1) z.1 z.2) / 2 ∂(ν.prod ν)) →
  ∀ (l : I → Fin 22) (f : W → I) (K U V : Matrix I I ℝ),
    (∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j) ∧
    (∀ x y : W, x 0 = true → y 0 = true →
      let i := f x
      let j := f y
      let pos (w : W) (k : ℕ) : ℤ :=
        ∑ a : Fin 22, if a.val < k then (if w a then 1 else -1) else 0
      let hit (a b : ℤ) : ℝ :=
        let gap (k : ℕ) := 2 + b * pos y k - a * pos x k
        Finset.univ.inf' Finset.univ_nonempty fun k : Fin 23 =>
          if gap k.val = 0 then (k.val : ℝ) else 22 + (|gap 22| : ℝ) / 2
      let cost (a b : I) (w : W) :=
        (if w (l a) then V a b else U a b) / (3/16) - U a b - V a b
      (i = j → ∀ k < l i, x k = y k) ∧
      (K i j + K j i) / 2 + (cost i j x + cost j i y) / 4 ≤
        (hit 1 (-1) + hit (-1) 1) / 4 +
        if i = j then ((l i).val + D) / 2 else (hit 1 1 + hit (-1) (-1)) / 4) →
  ∀ μ : Measure Route, IsProbabilityMeasure μ →
  ∃ p q : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
    ENNReal.ofReal (∑ i,
      let t := min (q i) (1 - q i)
      let u := ∑ j, U i j * p j
      let v := ∑ j, V i j * p j
      p i * (∑ j, K i j * p j) +
      (p i ^ 2 * max 0 (1 - 2 * (D - 1) * t * (1 - t)) +
        p i * (((1 - q i) * u + q i * v) / (3/16) - u - v)) / 2) ≤ expectedTime μ

/-- Finite witness. The parent Gram and the local blocks may be added into
one positive semidefinite G. K absorbs the imbalance Gram, so the pricing
test subtracts the two charges already included in K. -/
def H3 : Prop :=
  let I := Fin 14859
  let W := Fin 22 → Bool
  let D : ℝ := 233578988027236997861305243 / 54975371673600000000000000
  ∃ (l : I → Fin 22) (f : W → I) (G U V : Matrix I I ℝ),
    G.PosSemidef ∧
    let K : Matrix I I ℝ := Matrix.of fun i j => 36507223733 / 8589934592 +
      G i j + (∑ k, (U k i - V k i) * (U k j - V k j)) / 8
    (∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j) ∧
    (∀ x y : W, x 0 = true → y 0 = true →
      let i := f x
      let j := f y
      let pos (w : W) (k : ℕ) : ℤ :=
        ∑ a : Fin 22, if a.val < k then (if w a then 1 else -1) else 0
      let hit (a b : ℤ) : ℝ :=
        let gap (k : ℕ) := 2 + b * pos y k - a * pos x k
        Finset.univ.inf' Finset.univ_nonempty fun k : Fin 23 =>
          if gap k.val = 0 then (k.val : ℝ) else 22 + (|gap 22| : ℝ) / 2
      let cost (a b : I) (w : W) :=
        (if w (l a) then V a b else U a b) / (3/16) - U a b - V a b
      (i = j → ∀ k < l i, x k = y k) ∧
      (K i j + K j i) / 2 + (cost i j x + cost j i y) / 4 ≤
        (hit 1 (-1) + hit (-1) 1) / 4 +
        if i = j then ((l i).val + D) / 2 else (hit 1 1 + hit (-1) (-1)) / 4)

/-- The square completion for a nonnegative imbalance `z`. -/
theorem actionSquare {D t h p z : ℝ}
    (hD : D ≤ 17 / 4) (ht : 0 ≤ t) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hh : max 0 (1 - 2 * (D - 1) * t * (1 - t)) ≤ h) :
    0 ≤ p ^ 2 * h + p * (t / (3 / 16) - 1) * z + z ^ 2 / 4 := by
  rcases le_total t (3 / 16) with htc | hct
  · have hs : (1 - t / (3 / 16)) ^ 2 ≤ h := by
      have ha : 0 ≤ (17 / 4 - D) * t * (1 - t) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hD) ht) (by linarith only [htc])
      have hb : 0 ≤ t * (75 - 395 * t) :=
        mul_nonneg ht (by linarith only [htc])
      linarith only [(le_max_right _ _).trans hh, ha, hb]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg p),
      sq_nonneg (p * (1 - t / (3 / 16)) - z / 2)]
  · have hh0 : 0 ≤ h := (le_max_left _ _).trans hh
    exact add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg p) hh0)
        (mul_nonneg (mul_nonneg hp (by linarith only [hct])) hz))
      (div_nonneg (sq_nonneg z) (by norm_num))

/-- Local contribution of the diagonal continuation excess `h` and the
wrong-move charge `w` at one leaf. This version permits any valid lower
estimates for both charges and covers a zero-mass leaf as well. -/
theorem privateActionCorrectionLower {D q t h u v p w : ℝ}
    (hD : D ≤ 17 / 4) (ht : 0 ≤ t) (htq : t ≤ q) (htq' : t ≤ 1 - q)
    (hh : max 0 (1 - 2 * (D - 1) * t * (1 - t)) ≤ h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (hw : ((1 - q) * u + q * v) / (3 / 16) ≤ w) :
    p * (u + v) / 2 - (u - v) ^ 2 / 8 ≤ (p ^ 2 * h + p * w) / 2 := by
  rcases le_total v u with hvu | huv
  · have hz := sub_nonneg.mpr hvu
    have hprice : u + v + (t / (3 / 16) - 1) * (u - v) ≤ w := by
      linarith only [hw, hv, mul_nonneg (sub_nonneg.mpr htq') hz]
    linarith only [actionSquare hD ht hp hz hh, mul_le_mul_of_nonneg_left hprice hp]
  · have hz := sub_nonneg.mpr huv
    have hprice : u + v + (t / (3 / 16) - 1) * (v - u) ≤ w := by
      linarith only [hw, hu, mul_nonneg (sub_nonneg.mpr htq) hz]
    linarith only [actionSquare hD ht hp hz hh, mul_le_mul_of_nonneg_left hprice hp]

/-- Appendix B, the leafwise estimate leading to (B.1). Here `q` is the
conditional probability of a positive move, `p` the mass of the leaf, and
`u`, `v` the two nonnegative weighted masses requiring opposite signs. -/
theorem privateActionCorrection {D q t h u v p : ℝ}
    (hD : D ≤ 17 / 4) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : t = min q (1 - q))
    (hh : h = max 0 (1 - 2 * (D - 1) * t * (1 - t)))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) :
    p * (u + v) / 2 - (u - v) ^ 2 / 8 ≤
      (p ^ 2 * h + p * (((1 - q) * u + q * v) / (3 / 16))) / 2 := by
  subst t
  exact privateActionCorrectionLower hD (le_min hq (sub_nonneg.mpr hq'))
    (min_le_left _ _) (min_le_right _ _) hh.ge hu hv hp le_rfl

/-- Expanding the signed-action Gram gives exactly the sum of squared
imbalances at the leaves. This identity needs no support assumption. -/
lemma imbalance_gram {ι : Type} [Fintype ι] (U V : Matrix ι ι ℝ) (p : ι → ℝ) :
    (∑ i, p i * ∑ j, (∑ k, (U k i - V k i) * (U k j - V k j)) / 8 * p j) =
      ∑ k, ((∑ j, U k j * p j) - ∑ j, V k j * p j) ^ 2 / 8 := by
  let B (k i : ι) := U k i - V k i
  have expand (i : ι) :
      p i * (∑ j, (∑ k, B k i * B k j) / 8 * p j) =
        ∑ k, (B k i * p i) * (∑ j, B k j * p j) / 8 := by
    simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ i, p i * (∑ j, (∑ k, B k i * B k j) / 8 * p j)) = _
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_div, ← Finset.sum_mul, ← pow_two]
  simp only [B, sub_mul, Finset.sum_sub_distrib]

lemma combine_prices {ι : Type} [Fintype ι]
    (G U V : Matrix ι ι ℝ) (D γ : ℝ) (p q : ι → ℝ)
    (hG : G.PosSemidef) (hD : D ≤ 17 / 4)
    (hn : ∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    let K : Matrix ι ι ℝ := Matrix.of fun i j => γ + G i j +
      (∑ k, (U k i - V k i) * (U k j - V k j)) / 8
    γ ≤ ∑ i,
      let t := min (q i) (1 - q i)
      let u := ∑ j, U i j * p j
      let v := ∑ j, V i j * p j
      p i * (∑ j, K i j * p j) +
      (p i ^ 2 * max 0 (1 - 2 * (D - 1) * t * (1 - t)) +
        p i * (((1 - q i) * u + q i * v) / (3/16) - u - v)) / 2 := by
  intro K
  have hg : 0 ≤ ∑ i, p i * (∑ j, G i j * p j) := by
    simpa [dotProduct, Matrix.mulVec] using hG.dotProduct_mulVec_nonneg p
  have he : (∑ i, p i * ∑ j, K i j * p j) =
      γ + (∑ i, p i * ∑ j, G i j * p j) +
      ∑ i, ((∑ j, U i j * p j) - ∑ j, V i j * p j) ^ 2 / 8 := by
    rw [← imbalance_gram U V p]
    simp only [K, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_add,
      ← Finset.mul_sum, hs, mul_one, ← Finset.sum_mul, one_mul]
  refine le_trans (b := ∑ i, (p i * (∑ j, K i j * p j) -
    ((∑ j, U i j * p j) - ∑ j, V i j * p j) ^ 2 / 8)) ?_ ?_
  · rw [Finset.sum_sub_distrib, he, add_sub_cancel_right]
    exact le_add_of_nonneg_right hg
  · refine Finset.sum_le_sum fun i _ => ?_
    have hu : 0 ≤ ∑ j, U i j * p j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hn i j).1 (hp j)
    have hv : 0 ≤ ∑ j, V i j * p j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hn i j).2 (hp j)
    have hl := privateActionCorrection hD (hq i).1 (hq i).2 rfl rfl hu hv (hp i)
    dsimp only
    linarith only [hl]

/-- This conditional theorem gives strict separation, even though the
catalogue's lower-bound step only asks for a weak inequality. -/
theorem strict_lower (hd : H1) (ha : H2) (hf : H3) :
    (17 / 4 : ℝ≥0∞) < rendezvousValue := by
  obtain ⟨l, f, G, U, V, hg, htest⟩ := hf
  let D : ℝ := 233578988027236997861305243 / 54975371673600000000000000
  let γ : ℝ := 36507223733 / 8589934592
  have hD : D ≤ 17 / 4 := by norm_num [D]
  have hγ : (17 / 4 : ℝ≥0∞) < ENNReal.ofReal γ := by
    have r : (17 / 4 : ℝ) < γ := by norm_num [γ]
    have k := (ENNReal.ofReal_lt_ofReal_iff (by norm_num [γ] : 0 < γ)).2 r
    simpa [ENNReal.ofReal_div_of_pos] using k
  refine lt_of_lt_of_le hγ (le_iInf fun μ => ?_)
  let K : Matrix (Fin 14859) (Fin 14859) ℝ := Matrix.of fun i j => γ + G i j +
    (∑ k, (U k i - V k i) * (U k j - V k j)) / 8
  obtain ⟨p, q, hp, hs, hq, hcost⟩ :=
    ha D (by norm_num [D]) hD hd l f K U V htest μ.val μ.property
  exact (ENNReal.ofReal_le_ofReal (combine_prices G U V D γ p q hg hD htest.1 hp hs hq)).trans hcost

theorem refute_equality (hd : H1) (ha : H2) (hf : H3) :
    ¬ (rendezvousValue = 17 / 4) :=
  ne_of_gt (strict_lower hd ha hf)

theorem main : H1 → H2 → H3 → OMA.R_opg_rendezvous_on_a_line_R1.H1 := by
  intro hd ha hf
  exact (strict_lower hd ha hf).le

end OMA.R_opg_rendezvous_on_a_line_R1_H1_R2
