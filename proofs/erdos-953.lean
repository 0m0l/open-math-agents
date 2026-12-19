/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Ezio99 (upstream commit 7ab6d4552cf97baa76ae257ed32a9b79a3ffe03e).
Proof from @xor2k (PR #183088, commit bad3bb0900d069601cbbe47c9cf52fd4bd5c02e3).
Source: https://github.com/xor2k/open-math-agents/blob/bad3bb0900d069601cbbe47c9cf52fd4bd5c02e3/proofs/erdos-953.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_erdos_953

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform InnerProductSpace
  ComplexConjugate Convolution ContDiff Real

noncomputable section

namespace OMA.Erdos953

open S_erdos_953

namespace Lower

/- The digit construction and separation estimates are adapted from
   Erdős 466 (`Erdos466.erdos_466.variants.sarkozy`). -/

private def value {k : ℕ} (b : ℕ) : {m : ℕ} → (Fin m → Fin (k - 1)) → ℤ
  | 0, _ => 0
  | m + 1, d => value b (fun i => d i.castSucc) + (d (Fin.last m)).val * (b : ℤ) ^ m

private theorem value_step {k b m : ℕ} (d : Fin (m + 1) → Fin (k - 1)) :
    (value b d : ℝ) =
      (value b (fun i : Fin m => d i.castSucc) : ℝ) + (d (Fin.last m)).val * (b : ℝ) ^ m := by
  push_cast [value]
  rfl

private theorem value_bounds {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    ∀ {m : ℕ} (d : Fin m → Fin (k - 1)),
      0 ≤ (value b d : ℝ) ∧
        ((b : ℝ) - 1) * (value b d : ℝ) ≤ ((k : ℝ) - 2) * ((b : ℝ) ^ m - 1) := by
  intro m
  induction m with
  | zero =>
    intro d
    simp [value]
  | succ m ih =>
    intro d
    obtain ⟨hlo, hhi⟩ := ih (fun i => d i.castSucc)
    have hDigitNat : (d (Fin.last m)).val + 2 ≤ k := by
      have := (d (Fin.last m)).isLt
      omega
    have hDigit : ((d (Fin.last m)).val : ℝ) ≤ (k : ℝ) - 2 := by
      have h : ((d (Fin.last m)).val : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hDigitNat
      linarith
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hd : (((b : ℝ) - 1) * (b : ℝ) ^ m) * (d (Fin.last m)).val ≤
        (((b : ℝ) - 1) * (b : ℝ) ^ m) * ((k : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left hDigit (by positivity)
    rw [value_step, pow_succ]
    exact ⟨by positivity, by linarith only [hhi, hd]⟩

private theorem diff_bound {k b m : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b)
    (d e : Fin m → Fin (k - 1)) :
    ((b : ℝ) - 1) * |(value b d : ℝ) - (value b e : ℝ)| ≤ ((k : ℝ) - 2) * (b : ℝ) ^ m := by
  obtain ⟨hd0, hd⟩ := value_bounds hk hb d
  obtain ⟨he0, he⟩ := value_bounds hk hb e
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total (value b d : ℝ) (value b e : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hb') hd0, hk']
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hb') he0, hk']

private theorem spread {c p x y : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p) (hy : 1 ≤ |y|)
    (hx : c * |x| ≤ (c - 1) * p) :
    |y| * p ≤ c * |x + y * p| ∧ |x + y * p| ≤ 2 * |y| * p := by
  have hreverse : |y| * p ≤ |x + y * p| + |x| := by
    have h := abs_add_le (x + y * p) (-x)
    rw [show x + y * p + -x = y * p by ring, abs_neg, abs_mul, abs_of_nonneg hp] at h
    exact h
  have hscaled := mul_le_mul_of_nonneg_left hreverse (show 0 ≤ c by linarith)
  have hextra := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc)) hp
  have hsmall : |x| ≤ p := by
    have h1 : c * |x| ≤ c * p := by linarith only [hx, hp]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have habs := abs_add_le x (y * p)
  rw [abs_mul, abs_of_nonneg hp] at habs
  have hlarge := mul_le_mul_of_nonneg_right hy hp
  exact ⟨by linarith only [hscaled, hx, hextra], by linarith only [habs, hsmall, hlarge]⟩

private theorem digit_separation {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ} (d e : Fin m → Fin (k - 1)), d ≠ e →
      ∃ i : ℕ, ∃ D : ℝ, 1 ≤ D ∧ D ≤ k ∧
        D * (k : ℝ) ^ i ≤ (k : ℝ) * |(value k d : ℝ) - (value k e : ℝ)| ∧
        |(value k d : ℝ) - (value k e : ℝ)| ≤ 2 * D * (k : ℝ) ^ i ∧
        D * ((k : ℝ) ^ 2) ^ i ≤ 2 * |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| ∧
        |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| ≤ 2 * D * ((k : ℝ) ^ 2) ^ i := by
  intro m
  induction m with
  | zero =>
    intro d e hne
    exact (hne (Subsingleton.elim _ _)).elim
  | succ m ih =>
    intro d e hne
    let d' : Fin m → Fin (k - 1) := fun i => d i.castSucc
    let e' : Fin m → Fin (k - 1) := fun i => e i.castSucc
    by_cases htop : d (Fin.last m) = e (Fin.last m)
    · have hne' : d' ≠ e' := by
        intro h
        apply hne
        funext j
        refine Fin.lastCases htop (fun i => congrFun h i) j
      obtain ⟨i, D, hD, hDk, hx1, hx2, hy1, hy2⟩ := ih d' e' hne'
      have hdiff (b : ℕ) : (value b d : ℝ) - (value b e : ℝ) =
          (value b d' : ℝ) - (value b e' : ℝ) := by
        rw [value_step, value_step, htop]
        dsimp [d', e']
        ring
      rw [hdiff k, hdiff (k ^ 2)]
      exact ⟨i, D, hD, hDk, hx1, hx2, hy1, hy2⟩
    · let y : ℝ := (d (Fin.last m)).val - (e (Fin.last m)).val
      have hd : (d (Fin.last m)).val < k := by
        have := (d (Fin.last m)).isLt
        omega
      have he : (e (Fin.last m)).val < k := by
        have := (e (Fin.last m)).isLt
        omega
      have hnot : (d (Fin.last m)).val ≠ (e (Fin.last m)).val :=
        fun h => htop (Fin.ext h)
      have hy : 1 ≤ |y| := by
        rcases lt_or_gt_of_ne hnot with h | h
        · have hr : ((d (Fin.last m)).val : ℝ) + 1 ≤ (e (Fin.last m)).val := by
            exact_mod_cast h
          have : y ≤ -1 := by dsimp [y]; linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hr : ((e (Fin.last m)).val : ℝ) + 1 ≤ (d (Fin.last m)).val := by
            exact_mod_cast h
          have : 1 ≤ y := by dsimp [y]; linarith
          rwa [abs_of_nonneg (by linarith)]
      have hyk : |y| ≤ (k : ℝ) := by
        have hd' : ((d (Fin.last m)).val : ℝ) < (k : ℝ) := by exact_mod_cast hd
        have he' : ((e (Fin.last m)).val : ℝ) < (k : ℝ) := by exact_mod_cast he
        dsimp [y]
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (d (Fin.last m)).val,
          Nat.cast_nonneg (α := ℝ) (e (Fin.last m)).val]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 : 2 ≤ k ^ 2 := by nlinarith
      have htail₁ := diff_bound hk hk d' e'
      have htail₂ := diff_bound hk hk2 d' e'
      push_cast at htail₂
      set x := |(value k d' : ℝ) - (value k e' : ℝ)| with hx
      set z := |(value (k ^ 2) d' : ℝ) - (value (k ^ 2) e' : ℝ)| with hz
      set p := (k : ℝ) ^ m with hp
      set q := ((k : ℝ) ^ 2) ^ m with hq
      have hp0 : 0 ≤ p := by positivity
      have hq0 : 0 ≤ q := by positivity
      have htail₁' : (k : ℝ) * x ≤ ((k : ℝ) - 1) * p := by
        have h := mul_le_mul_of_nonneg_left htail₁ (show 0 ≤ (k : ℝ) by positivity)
        have h' := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hp0
        have hres : ((k : ℝ) - 1) * ((k : ℝ) * x) ≤
            ((k : ℝ) - 1) * (((k : ℝ) - 1) * p) := by
          linarith only [h, hp0]
        exact le_of_mul_le_mul_left hres (by linarith)
      have htail₂' : 2 * z ≤ (2 - 1) * q := by
        have h := mul_le_mul_of_nonneg_left htail₂ (by norm_num : (0 : ℝ) ≤ 2)
        have hpoly : (2 : ℝ) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 2 - 1 := by
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
        have hprod := mul_le_mul_of_nonneg_right hpoly hq0
        have hres : ((k : ℝ) ^ 2 - 1) * (2 * z) ≤
            ((k : ℝ) ^ 2 - 1) * ((2 - 1) * q) := by
          linarith only [h, hprod]
        exact le_of_mul_le_mul_left hres (by nlinarith)
      have hdiff (b : ℕ) : (value b d : ℝ) - (value b e : ℝ) =
          (value b d' : ℝ) - (value b e' : ℝ) + y * (b : ℝ) ^ m := by
        simp only [value_step, d', e', y]
        ring
      rw [hdiff k, hdiff (k ^ 2)]
      push_cast
      have h₁ := spread (c := (k : ℝ)) (by linarith) hp0 hy htail₁'
      have h₂ := spread (c := 2) (by norm_num) hq0 hy htail₂'
      exact ⟨m, |y|, hy, hyk, h₁.1, h₁.2, h₂.1, h₂.2⟩


private def height {k m : ℕ} (d : Fin m → Fin (k - 1)) : ℤ :=
  8 * (k : ℤ) ^ 2 * value (k ^ 2) d

private noncomputable def point {k m : ℕ} (d : Fin m → Fin (k - 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(value k d : ℝ), (height d : ℝ)]

private theorem point_first {k m : ℕ} (d : Fin m → Fin (k - 1)) :
    point d 0 = (value k d : ℝ) := by simp [point]

private theorem point_second {k m : ℕ} (d : Fin m → Fin (k - 1)) :
    point d 1 = (height d : ℝ) := by simp [point]

private theorem point_dist {k m : ℕ} (d e : Fin m → Fin (k - 1)) :
    dist (point d) (point e) =
      Real.sqrt (((|height d - height e| : ℤ) : ℝ) ^ 2 +
        |(value k d : ℝ) - (value k e : ℝ)| ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, point_first, point_second, Real.dist_eq, Int.cast_abs,
    Int.cast_sub]
  rw [add_comm]

private theorem point_injective {k m : ℕ} (hk : 2 ≤ k) :
    Function.Injective (@point k m) := by
  intro d e h
  by_contra hne
  obtain ⟨i, D, hD, _, hx, _, _, _⟩ := digit_separation hk d e hne
  have heq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  simp only [point_first] at heq
  rw [heq, sub_self, abs_zero, mul_zero] at hx
  exact (not_le_of_gt (show 0 < D * (k : ℝ) ^ i by positivity)) hx

private theorem integer_gap {x δ : ℝ} (a n : ℤ)
    (hleft : (a : ℝ) + δ < x) (hright : x < (a : ℝ) + 1 - δ) :
    δ < |x - (n : ℝ)| := by
  have hz : n ≤ a ∨ a + 1 ≤ n := by omega
  rcases hz with hza | haz
  · have hza' : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast hza
    exact (show δ < x - (n : ℝ) by linarith).trans_le (le_abs_self _)
  · have haz' : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast haz
    exact (show δ < -(x - (n : ℝ)) by linarith).trans_le (neg_le_abs _)

private theorem sqrt_separated {δ r : ℝ} (a : ℤ) (ha : 1 ≤ a) (hδ : 0 < δ)
    (hδhalf : δ < 1 / 2) (hlo : 3 * δ * (a : ℝ) ≤ r) (hhi : r ≤ (a : ℝ)) :
    ∀ n : ℤ, δ < |Real.sqrt ((a : ℝ) ^ 2 + r) - (n : ℝ)| := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hr : 0 ≤ r := (by positivity : 0 ≤ 3 * δ * (a : ℝ)).trans hlo
  have hs : 0 ≤ (a : ℝ) ^ 2 + r := by positivity
  have hsq := Real.sq_sqrt hs
  have hnonneg := Real.sqrt_nonneg ((a : ℝ) ^ 2 + r)
  intro n
  apply integer_gap a n
  · by_contra! h
    have hsq' : (Real.sqrt ((a : ℝ) ^ 2 + r)) ^ 2 ≤ ((a : ℝ) + δ) ^ 2 := by
      gcongr
    have hgap : 0 < δ * ((a : ℝ) - δ) := mul_pos hδ (by linarith)
    nlinarith only [hsq', hsq, hgap, hlo]
  · by_contra! h
    have hsq' : ((a : ℝ) + 1 - δ) ^ 2 ≤ (Real.sqrt ((a : ℝ) ^ 2 + r)) ^ 2 := by
      have : 0 ≤ (a : ℝ) + 1 - δ := by linarith
      gcongr
    have hgap : 0 ≤ (a : ℝ) * (1 - 2 * δ) :=
      mul_nonneg (by linarith) (by linarith)
    have hpos : 0 < (1 - δ) ^ 2 := by
      have hd : 0 < 1 - δ := by linarith
      positivity
    nlinarith only [hsq', hsq, hgap, hpos, hhi]

private theorem point_separated {k m : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ < 1 / 2) (hsmall : 48 * δ * (k : ℝ) ^ 4 ≤ 1)
    (d e : Fin m → Fin (k - 1)) (hne : d ≠ e) :
    ∀ n : ℤ, δ < |dist (point d) (point e) - (n : ℝ)| := by
  obtain ⟨i, D, hD, hDk, hx₁, hx₂, hy₁, hy₂⟩ := digit_separation hk d e hne
  let p : ℝ := (k : ℝ) ^ i
  let x : ℝ := |(value k d : ℝ) - (value k e : ℝ)|
  let a : ℤ := |height d - height e|
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by dsimp [p]; positivity
  have hx0 : 0 ≤ x := abs_nonneg _
  have hx1 : D * p ≤ (k : ℝ) * x := hx₁
  have hx2 : x ≤ 2 * D * p := hx₂
  have hpow : ((k : ℝ) ^ 2) ^ i = p ^ 2 := by dsimp [p]; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow] at hy₁ hy₂
  have haEq : (a : ℝ) = 8 * (k : ℝ) ^ 2 *
      |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| := by
    dsimp [a, height]
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have haLo : 4 * (k : ℝ) ^ 2 * D * p ^ 2 ≤ (a : ℝ) := by
    rw [haEq]
    have h := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 4 * (k : ℝ) ^ 2 by positivity)
    linarith only [h]
  have haHi : (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * D * p ^ 2 := by
    rw [haEq]
    have h := mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity)
    linarith only [h]
  have ha : 1 ≤ a := by
    have hl : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) haLo
    have hn : 0 < a := by exact_mod_cast hl
    omega
  have hupper : x ^ 2 ≤ (a : ℝ) := by
    have hD2 : D ≤ (k : ℝ) ^ 2 := hDk.trans (by nlinarith [sq_nonneg ((k : ℝ) - 1)])
    calc
      x ^ 2 ≤ (2 * D * p) ^ 2 := by gcongr
      _ = 4 * D * p ^ 2 * D := by ring
      _ ≤ 4 * D * p ^ 2 * (k : ℝ) ^ 2 := by gcongr
      _ = 4 * (k : ℝ) ^ 2 * D * p ^ 2 := by ring
      _ ≤ (a : ℝ) := haLo
  have hlower : (a : ℝ) ≤ 16 * (k : ℝ) ^ 4 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (show (D * p) ^ 2 ≤ ((k : ℝ) * x) ^ 2 by gcongr)
      (show 0 ≤ 16 * (k : ℝ) ^ 2 by positivity)
    calc
      (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * D * p ^ 2 := haHi
      _ ≤ 16 * (k : ℝ) ^ 2 * (D * p) ^ 2 := by
        have hDsq : D ≤ D ^ 2 := by nlinarith [sq_nonneg (D - 1)]
        calc
          _ = (16 * (k : ℝ) ^ 2 * p ^ 2) * D := by ring
          _ ≤ (16 * (k : ℝ) ^ 2 * p ^ 2) * D ^ 2 :=
            mul_le_mul_of_nonneg_left hDsq (by positivity)
          _ = _ := by ring
      _ ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) * x) ^ 2 := h
      _ = _ := by ring
  have hl : 3 * δ * (a : ℝ) ≤ x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 3 * δ by positivity)
    have h' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg x)
    linarith only [h, h']
  rw [point_dist]
  exact sqrt_separated a ha hδ hδhalf hl hupper

private theorem value_le_pow {k b m : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b)
    (d : Fin m → Fin (k - 1)) : (value b d : ℝ) ≤ (b : ℝ) ^ m := by
  have hb : 2 ≤ b := hk.trans hkb
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkb' : (k : ℝ) ≤ b := by exact_mod_cast hkb
  have hpow : 1 ≤ (b : ℝ) ^ m := one_le_pow₀ (by linarith)
  have h := (value_bounds hk hb d).2
  have h' : ((b : ℝ) - 1) * (value b d : ℝ) ≤ ((b : ℝ) - 1) * (b : ℝ) ^ m := by
    calc
      _ ≤ ((k : ℝ) - 2) * ((b : ℝ) ^ m - 1) := h
      _ ≤ ((b : ℝ) - 1) * (b : ℝ) ^ m :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact le_of_mul_le_mul_left h' (by linarith)

private theorem point_closedBall {k m : ℕ} (hk : 2 ≤ k) (d : Fin m → Fin (k - 1)) :
    point d ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m) := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2' : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk2
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let B : ℝ := 8 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h₁ := value_le_pow hk le_rfl d
  have h₂ := value_le_pow hk hk2 d
  push_cast at h₂
  have hq : (k : ℝ) ^ m ≤ ((k : ℝ) ^ 2) ^ m := by gcongr
  have hBD : ((k : ℝ) ^ 2) ^ m ≤ B := by
    dsimp [B]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 8 * (k : ℝ) ^ 2 by nlinarith) (by positivity : 0 ≤ ((k : ℝ) ^ 2) ^ m)
  have h₁' := (h₁.trans hq).trans hBD
  have h₂' : (height d : ℝ) ≤ B := by
    dsimp [height, B]
    push_cast
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₁0 := (value_bounds hk hk d).1
  have h₂0 : 0 ≤ (height d : ℝ) := by
    have hv := (value_bounds hk (hk.trans hk2) d).1
    dsimp [height]
    push_cast
    positivity
  have hs₁ : (value k d : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
  have hs₂ : (height d : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
  rw [mem_closedBall, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, point_first, point_second, PiLp.zero_apply,
    Real.dist_eq, sub_zero, sq_abs]
  rw [show 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m = 2 * B by dsimp [B]; ring,
    Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [hs₁, hs₂, sq_nonneg B]⟩


private theorem disks {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {r : ℝ}
    (hr : 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m + 1 ≤ r) :
    (↑((k - 1) ^ m) : ℝ≥0∞) * volume (ball (0 : Plane) (1 / (192 * (k : ℝ) ^ 4))) ≤
      maxMeasure r := by
  let δ : ℝ := 1 / (48 * (k : ℝ) ^ 4)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 48 * δ * (k : ℝ) ^ 4 = 1 := by dsimp [δ]; field_simp
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hδ' : δ < 1 / 2 := by
    dsimp [δ]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  let rad := δ / 4
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad2 : 2 * rad < δ := by dsimp [rad]; linarith
  have hrad1 : rad < 1 := by linarith
  have hradeq : rad = 1 / (192 * (k : ℝ) ^ 4) := by dsimp [rad, δ]; ring
  let D := Fin m → Fin (k - 1)
  let B : D → Set Plane := fun d => ball (point d) rad
  have hgap (d e : D) (hne : d ≠ e) (n : ℤ) :
      δ < |dist (point d) (point e) - (n : ℝ)| :=
    point_separated hk hδ hδ' hsmall.le d e hne n
  have hmeas (d : D) : MeasurableSet (B d) := isOpen_ball.measurableSet
  have hdist {a b : Plane} {d e : D} (ha : a ∈ B d) (hb : b ∈ B e) :
      |dist (point d) (point e) - dist a b| < 2 * rad := by
    apply (show |dist (point d) (point e) - dist a b| ≤ _ by
      simpa only [Real.dist_eq] using dist_dist_dist_le (point d) (point e) a b).trans_lt
    rw [dist_comm (point d) a, dist_comm (point e) b]
    simpa [two_mul] using add_lt_add (mem_ball.mp ha) (mem_ball.mp hb)
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro d e hne
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h := hdist hx hy
    simp only [dist_self, sub_zero] at h
    exact (not_lt_of_ge (h.trans hrad2).le) (by simpa using hgap d e hne 0)
  have hadm : Admissible r (⋃ d : D, B d) := by
    refine ⟨MeasurableSet.iUnion hmeas, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, hd⟩ := mem_iUnion.mp ha
      have hp := mem_closedBall.mp (point_closedBall hk d)
      have hd' := mem_ball.mp hd
      exact mem_ball.mpr <| (dist_triangle a (point d) 0).trans_lt (by linarith)
    · intro a ha b hb hab n hn
      obtain ⟨d, hd⟩ := mem_iUnion.mp ha
      obtain ⟨e, he⟩ := mem_iUnion.mp hb
      by_cases h : d = e
      · subst e
        have hclose := (dist_triangle_right a b (point d)).trans_lt
          (add_lt_add (mem_ball.mp hd) (mem_ball.mp he))
        have hn0 : (0 : ℝ) < (n : ℝ) := hn ▸ dist_pos.mpr hab
        have hnZ : (0 : ℤ) < n := by exact_mod_cast hn0
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      · have := hdist hd he
        rw [hn] at this
        exact (not_lt_of_ge (this.trans hrad2).le) (hgap d e h n)
  have hvol (d : D) : volume (B d) = volume (ball (0 : Plane) rad) := by
    simp [B, EuclideanSpace.volume_ball_fin_two]
  rw [← hradeq, ← show volume (⋃ d : D, B d) =
      (↑((k - 1) ^ m) : ℝ≥0∞) * volume (ball (0 : Plane) rad) by
    rw [measure_iUnion hd hmeas]
    simp [hvol, D]]
  exact le_iSup_of_le _ (le_iSup_of_le hadm le_rfl)

theorem bound (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ r : ℝ in atTop, ENNReal.ofReal (c * r ^ ((1 : ℝ) / 2 - ε)) ≤ maxMeasure r := by
  let η := min ε (1 / 4)
  let α : ℝ := 1 / 2 - η
  have hη : 0 < η := lt_min hε (by norm_num)
  have hα : 0 < α := by dsimp [α]; linarith [min_le_right ε (1 / 4 : ℝ)]
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 2 * η by positivity)).eventually_ge_atTop (2 : ℝ))
  obtain ⟨k, hk⟩ := exists_nat_ge (max K 2)
  have hkR : (2 : ℝ) ≤ k := (le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := by exact_mod_cast hkR
  have hk0 : (0 : ℝ) < k := by linarith
  have hkg : (2 : ℝ) ≤ (k : ℝ) ^ (2 * η) := hK k ((le_max_left _ _).trans hk)
  let q : ℝ := (k : ℝ) ^ 2
  let H : ℝ := 16 * q + 1
  let v : ENNReal := volume (ball (0 : Plane) (1 / (192 * (k : ℝ) ^ 4)))
  have hv : 0 < v := measure_ball_pos volume _ (by positivity)
  have hvt : v ≠ ⊤ := measure_ball_lt_top.ne
  have hq : 1 < q := by dsimp [q]; nlinarith
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hbase : q ^ α ≤ ((k - 1 : ℕ) : ℝ) := by
    have hh : q ^ α * (k : ℝ) ^ (2 * η) = k := by
      dsimp [q]
      rw [← Real.rpow_natCast_mul hk0.le, ← Real.rpow_add hk0,
        show (↑(2 : ℕ) : ℝ) * α + 2 * η = 1 by dsimp [α]; ring, Real.rpow_one]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have := mul_le_mul_of_nonneg_left hkg (show 0 ≤ q ^ α by positivity)
    linarith
  have hvR := ENNReal.toReal_pos hv.ne' hvt
  refine ⟨v.toReal / (H * q) ^ α, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H] with r hr
  have hr1 : 1 ≤ r := hH.trans hr
  have hr0 : 0 < r := by linarith
  have hH0 : 0 < H := by linarith
  let u := (Real.log r - Real.log H) / Real.log q
  let m := ⌊u⌋₊
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hH0 hr)) hlog.le
  have hmlo : (m : ℝ) ≤ u := Nat.floor_le hu
  have hmhi : u < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscale (j : ℕ) : Real.log (H * q ^ j) = Real.log H + (j : ℝ) * Real.log q := by
    rw [Real.log_mul hH0.ne' (by positivity), Real.log_pow]
  have hlo : H * q ^ m ≤ r := by
    apply (Real.log_le_log_iff (by positivity) hr0).1
    rw [hscale]
    have := (le_div_iff₀ hlog).1 hmlo
    linarith
  have hhi : r ≤ H * q ^ (m + 1) := by
    apply (Real.log_le_log_iff hr0 (by positivity)).1
    rw [hscale, Nat.cast_succ]
    have := (div_lt_iff₀ hlog).1 hmhi
    linarith
  have hrad : 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m + 1 ≤ r := by
    apply le_trans _ hlo
    change 16 * q * q ^ m + 1 ≤ (16 * q + 1) * q ^ m
    linarith [one_le_pow₀ hq.le (n := m)]
  have he : r ^ ((1 : ℝ) / 2 - ε) ≤ r ^ α :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by dsimp [α, η]; linarith [min_le_left ε (1 / 4 : ℝ)])
  have hpow : r ^ α ≤ (H * q) ^ α * ((k - 1 : ℕ) : ℝ) ^ m := by
    calc
      r ^ α ≤ (H * q ^ (m + 1)) ^ α := Real.rpow_le_rpow hr0.le hhi hα.le
      _ = (H * q) ^ α * (q ^ α) ^ m := by
        rw [pow_succ, show H * (q ^ m * q) = (H * q) * q ^ m by ring,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (by positivity)]
      _ ≤ _ := by gcongr
  have hp : 0 < (H * q) ^ α := by positivity
  have hc : v.toReal / (H * q) ^ α * r ^ ((1 : ℝ) / 2 - ε) ≤
      v.toReal * ((k - 1 : ℕ) : ℝ) ^ m := by
    calc
      _ ≤ v.toReal / (H * q) ^ α * ((H * q) ^ α * ((k - 1 : ℕ) : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (he.trans hpow) (by positivity)
      _ = _ := by field_simp
  refine (ENNReal.ofReal_le_ofReal hc).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvt,
    ← Nat.cast_pow, ENNReal.ofReal_natCast, mul_comm]
  exact disks hk2 m hrad

end Lower

namespace Upper

open Real

/- The cosine wave multiplier is the derivative in the radius of a disk
density whose projection on a diameter is constant. A finite square of
exponentials makes the sum of the wave pairings nonnegative. Off the
integer circles the differentiated densities are nonpositive, and the
first integer above each distance provides a contribution of order
the inverse square root of the radius. -/

private def corr (f : 𝓢(ℂ, ℝ)) (z : ℂ) : ℝ := ∫ x, f x * f (x - z)
private def phase (z ξ : ℂ) : ℝ := 2 * Real.pi * ⟪z, ξ⟫_ℝ

private theorem corr_spectrum (f : 𝓢(ℂ, ℝ)) :
    ∃ W : ℂ → ℝ, Continuous W ∧ Integrable W ∧ (∀ ξ, 0 ≤ W ξ) ∧
      (∀ z, corr f z = ∫ ξ, Real.cos (phase z ξ) * W ξ) := by
  let F : 𝓢(ℂ, ℂ) := f.postcompCLM Complex.ofRealCLM
  let F' : 𝓢(ℂ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg (E := ℂ) ℝ).toContinuousLinearEquiv F
  let B := ContinuousLinearMap.mul ℂ ℂ
  let G := SchwartzMap.convolution B F F'
  have hf (x : ℂ) : F x = (f x : ℂ) := rfl
  have hf' (x : ℂ) : F' x = (f (-x) : ℂ) := rfl
  have hG (z : ℂ) : G z = (corr f z : ℂ) := by
    rw [show G z = (F ⋆[B] F') z from SchwartzMap.convolution_apply B F F' z,
      convolution_def]
    change (∫ x : ℂ, F x * F' (z - x)) = _
    simp only [hf, hf', neg_sub, ← Complex.ofReal_mul, corr]
    exact integral_complex_ofReal
  have hconj (ξ : ℂ) : (𝓕 F') ξ = conj ((𝓕 F) ξ) := by
    have H := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg (E := ℂ) ℝ)
      (F : ℂ → ℂ) ξ
    have H' : (F' : ℂ → ℂ) = (F : ℂ → ℂ) ∘ LinearIsometryEquiv.neg (E := ℂ) ℝ := by rfl
    rw [SchwartzMap.fourier_coe, H', H, SchwartzMap.fourier_coe,
      Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    have hneg : (LinearIsometryEquiv.neg (E := ℂ) ℝ) ξ = -ξ := rfl
    simp only [hf, hneg, smul_eq_mul, inner_neg_right,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  let W : ℂ → ℝ := fun ξ => ‖(𝓕 F) ξ‖ ^ 2
  have hW (ξ : ℂ) : (𝓕 G) ξ = (W ξ : ℂ) := by
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      hconj]
    change (𝓕 F) ξ * conj ((𝓕 F) ξ) = _
    rw [Complex.mul_conj, ← Complex.sq_norm]
  have hWint : Integrable W := by
    let R := (𝓕 G).postcompCLM Complex.reCLM
    have hR (ξ : ℂ) : R ξ = W ξ := by
      simp only [R, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, hW, Complex.ofReal_re]
    exact R.integrable.congr (Eventually.of_forall hR)
  refine ⟨W, by dsimp [W]; exact (𝓕 F).continuous.norm.pow 2, hWint, fun _ => sq_nonneg _, fun z => ?_⟩
  have hInv : G z = ∫ ξ, Complex.exp (↑(phase z ξ) * Complex.I) * (W ξ : ℂ) := by
    calc
      G z = (𝓕⁻ (𝓕 G)) z := by simp
      _ = _ := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        simp only [hW, phase, smul_eq_mul, real_inner_comm]
  have hInt : Integrable (fun ξ => Complex.exp (↑(phase z ξ) * Complex.I) * (W ξ : ℂ)) :=
    hWint.ofReal.bdd_mul ((by unfold phase; fun_prop : Continuous
      (fun ξ : ℂ => Complex.exp (↑(phase z ξ) * Complex.I))).aestronglyMeasurable)
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have := congrArg Complex.re hInv
  rw [hG, Complex.ofReal_re] at this
  refine this.trans ?_
  have hi := (integral_re hInt).symm
  refine hi.trans ?_
  apply integral_congr_ae
  filter_upwards with ξ
  change (Complex.exp (↑(phase z ξ) * Complex.I) * (W ξ : ℂ)).re = _
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]

private theorem int_corr (f : 𝓢(ℂ, ℝ)) :
    (∫ z, corr f z) = (∫ x, f x) ^ 2 := by
  let F : 𝓢(ℂ, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg (E := ℂ) ℝ).toContinuousLinearEquiv f
  have hF (x : ℂ) : F x = f (-x) := rfl
  have heq : corr f = f ⋆[ContinuousLinearMap.mul ℝ ℝ] F := by
    funext z
    simp [corr, convolution_def, hF]
  rw [heq, integral_convolution _ f.integrable F.integrable]
  change (∫ x, f x) * (∫ x, F x) = _
  have h : (∫ x, F x) = ∫ x, f x := by
    simp only [hF]
    exact integral_neg_eq_self f volume
  rw [h, pow_two]

private theorem compact_bump {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {r : ℝ} (hKr : K ⊆ ball 0 r) (N : ℕ)
    (hKdist : ∀ x ∈ K, ∀ y ∈ K, ∀ n : ℕ, 0 < n → dist x y ≠ n) :
    ∃ (f : 𝓢(ℂ, ℝ)) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ K, f x = 1) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, f x ≠ 0 → x ∈ ball 0 r) ∧
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∀ i : Fin N, δ ≤ |dist x y - ((i : ℕ) + 1 : ℝ)|) := by
  let D := (fun xy : ℂ × ℂ => dist xy.1 xy.2) '' (K ×ˢ K)
  let T : Set ℝ := range (fun i : Fin N => ((i : ℕ) : ℝ) + 1)
  have hD : IsCompact D := (hK.prod hK).image (by fun_prop)
  have hT : IsClosed T := (finite_range _).isClosed
  have hDT : Disjoint D T := by
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨⟨x, y⟩, hxy, rfl⟩ ⟨i, hi⟩
    exact hKdist x hxy.1 y hxy.2 ((i : ℕ) + 1) (by omega) (by simpa using hi.symm)
  obtain ⟨δ, hδ, hgap⟩ := hDT.exists_thickenings hD hT
  let U := thickening (δ / 2) K ∩ ball 0 r
  have hU : IsOpen U := isOpen_thickening.inter isOpen_ball
  have hKU : K ⊆ U :=
    subset_inter (self_subset_thickening (half_pos hδ) K) hKr
  obtain ⟨u, hUu, hu, hur⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hu.continuous.continuousOn
  have hup : 0 < u p :=
    lt_of_le_of_ne (hur (mem_range_self p)).1
      (Ne.symm (Function.mem_support.mp (show p ∈ Function.support u by rw [hUu]; exact hKU hp)))
  let v : ℂ → ℝ := fun z => Real.smoothTransition (u z / u p)
  have hv : ContDiff ℝ ∞ v :=
    Real.smoothTransition.contDiff.comp (hu.div_const _)
  have hvU : Function.support v ⊆ U := by
    intro z hz
    by_contra hn
    have he : u z = 0 := Function.notMem_support.mp (show z ∉ Function.support u by rwa [hUu])
    exact hz (by simp [v, he])
  let f := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) r)
    (hvU.trans (inter_subset_right.trans ball_subset_closedBall))).toSchwartzMap hv
  have hf (z : ℂ) : f z = v z := rfl
  refine ⟨f, δ, hδ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf]
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hup).2 (by simpa using hmin hx))
  · intro x
    rw [hf]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    exact (hvU (show x ∈ Function.support v from hx)).2
  · intro x y hx hy i
    obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp
      (hvU (show x ∈ Function.support v from hx)).1
    obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.mp
      (hvU (show y ∈ Function.support v from hy)).1
    have h₁ : dist x y ∈ thickening δ D :=
      mem_thickening_iff.mpr ⟨dist a b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩,
        (dist_dist_dist_le x y a b).trans_lt (by linarith)⟩
    by_contra! h
    exact Set.disjoint_left.mp hgap h₁ (mem_thickening_iff.mpr
      ⟨_, mem_range_self i, by rwa [Real.dist_eq]⟩)

private def disk (a : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < a then (√(a ^ 2 - ‖z‖ ^ 2))⁻¹ else 0

private theorem disk_nonneg (a : ℝ) (z : ℂ) : 0 ≤ disk a z := by
  unfold disk
  split <;> positivity

private theorem measurable_disk (a : ℝ) : Measurable (disk a) := by
  unfold disk
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
    measurable_const

private theorem slice_integral {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => (√(b ^ 2 - y ^ 2))⁻¹) (Ioo (-b) b) ∧
      (∫ y in Ioo (-b) b, (√(b ^ 2 - y ^ 2))⁻¹) = π := by
  let f : ℝ → ℝ := fun θ => b * sin θ
  let g : ℝ → ℝ := fun y => (√(b ^ 2 - y ^ 2))⁻¹
  let s := Ioo (-(π / 2)) (π / 2)
  have hc : Continuous f := by fun_prop
  have hm : StrictMonoOn f (Icc (-(π / 2)) (π / 2)) :=
    fun x hx y hy h => mul_lt_mul_of_pos_left (Real.strictMonoOn_sin hx hy h) hb
  have himg : f '' s = Ioo (-b) b := by
    have H := hc.continuousOn.image_Ioo_of_strictMonoOn
      (show -(π / 2) ≤ π / 2 by linarith [pi_pos]) hm
    simpa [f, s, Real.sin_neg, Real.sin_pi_div_two] using H
  have hd (x : ℝ) (_ : x ∈ s) :
      HasDerivWithinAt f (b * cos x) s x :=
    ((Real.hasDerivAt_sin x).const_mul b).hasDerivWithinAt
  have hci : ∀ x ∈ s, |b * cos x| • g (f x) = 1 := by
    intro x hx
    have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := hx
    have hp : 0 < b * cos x := mul_pos hb (Real.cos_pos_of_mem_Ioo hx')
    have hs : b ^ 2 - f x ^ 2 = (b * cos x) ^ 2 := by
      dsimp [f]
      nlinarith only [
        congrArg (fun t : ℝ => b ^ 2 * t) (Real.sin_sq_add_cos_sq x)]
    dsimp [g]
    rw [hs, Real.sqrt_sq hp.le, abs_of_pos hp, mul_inv_cancel₀ hp.ne']
  have hi : Set.InjOn f s := hm.injOn.mono Ioo_subset_Icc_self
  have hs : MeasurableSet s := measurableSet_Ioo
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hi]
    have hst : volume s ≠ ⊤ := by simp [s, Real.volume_Ioo]
    refine Integrable.congr (integrableOn_const (C := (1 : ℝ)) hst) ?_
    exact (ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => (hci x hx).symm)
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul hs hd hi]
    rw [setIntegral_congr_fun hs hci, setIntegral_const]
    simp [s, Real.volume_Ioo, Measure.real, Real.pi_nonneg]

private theorem disk_slice {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun y : ℝ => disk a (Complex.measurableEquivRealProd.symm (x, y))) ∧
    (∫ y, disk a (Complex.measurableEquivRealProd.symm (x, y))) =
      (Ioo (-a) a).indicator (fun _ => π) x := by
  let d : ℝ → ℝ := fun y => disk a (Complex.measurableEquivRealProd.symm (x, y))
  have hs (y : ℝ) :
      ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hiff (y : ℝ) :
      ‖Complex.measurableEquivRealProd.symm (x, y)‖ < a ↔ x ^ 2 + y ^ 2 < a ^ 2 := by
    rw [← hs]
    constructor <;> intro H <;>
      nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm (x, y))]
  change Integrable d ∧ (∫ y, d y) = _
  by_cases hx : x ∈ Ioo (-a) a
  · have hx' : -a < x ∧ x < a := hx
    have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hx'.2) (by linarith : 0 < a + x)]
    let b := √(a ^ 2 - x ^ 2)
    have hb : 0 < b := Real.sqrt_pos.2 hpos
    have hb2 : b ^ 2 = a ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    have he : d = (Ioo (-b) b).indicator (fun y => (√(b ^ 2 - y ^ 2))⁻¹) := by
      funext y
      have hh : ‖Complex.measurableEquivRealProd.symm (x, y)‖ < a ↔ y ∈ Ioo (-b) b := by
        rw [hiff]
        change _ ↔ -b < y ∧ y < b
        rw [show x ^ 2 + y ^ 2 < a ^ 2 ↔ y ^ 2 < b ^ 2 by rw [hb2]; constructor <;> intro H <;> linarith,
          ← abs_lt, ← sq_abs y, sq_lt_sq₀ (abs_nonneg _) hb.le]
      by_cases hy : y ∈ Ioo (-b) b
      · simp only [d, disk, if_pos (hh.2 hy), indicator_of_mem hy, hs, hb2]
        ring_nf
      · simp only [d, disk, if_neg (mt hh.1 hy), indicator_of_notMem hy]
    rw [he, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      indicator_of_mem hx]
    exact slice_integral hb
  · have hx2 : a ^ 2 ≤ x ^ 2 := by
      have hax : a ≤ |x| := le_of_not_gt (fun h => hx (abs_lt.mp h))
      simpa [sq_abs] using (sq_le_sq₀ ha.le (abs_nonneg x)).2 hax
    have he : d = 0 := by
      funext y
      have h : ¬ ‖Complex.measurableEquivRealProd.symm (x, y)‖ < a :=
        fun h => by linarith [(hiff y).1 h, sq_nonneg y]
      unfold d disk
      rw [if_neg h]
      rfl
    simp [he, hx]

private theorem disk_int {a : ℝ} (ha : 0 < a) : Integrable (disk a) := by
  let e := Complex.measurableEquivRealProd
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hP : Integrable (fun p : ℝ × ℝ => disk a (e.symm p)) (volume.prod volume) := by
    apply (integrable_prod_iff ((measurable_disk a).comp e.symm.measurable).aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun x => (disk_slice ha x).1
    · change Integrable (fun x : ℝ => ∫ y : ℝ, ‖disk a (e.symm (x, y))‖)
      have hh : (fun x : ℝ => ∫ y : ℝ, ‖disk a (e.symm (x, y))‖) =
          fun x : ℝ => ∫ y : ℝ, disk a (Complex.measurableEquivRealProd.symm (x, y)) := by
        funext x
        apply integral_congr_ae
        exact Eventually.of_forall fun y => Real.norm_of_nonneg (disk_nonneg _ _)
      rw [hh]
      simp_rw [(disk_slice ha _).2]
      exact (integrable_indicator_iff measurableSet_Ioo).2
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  rw [← he.integrable_comp_emb e.symm.measurableEmbedding]
  simpa only [Measure.volume_eq_prod, Function.comp_def, e] using hP

private theorem disk_cos {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    (∫ z, disk a z * Real.cos (phase z ξ)) =
      π * (∫ x in -a..a, Real.cos ((2 * π * ‖ξ‖) * x)) := by
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, e (‖ξ‖ : ℂ) = ξ := by
    by_cases h : ξ = 0
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, by simp [h]⟩
    · let c : Circle := ⟨ξ / ↑‖ξ‖, by simp [Submonoid.unitSphere, h]⟩
      refine ⟨rotation c, ?_⟩
      change ξ / (↑‖ξ‖ : ℂ) * ↑‖ξ‖ = ξ
      exact div_mul_cancel₀ _ (by simp [h])
  let L : ℂ → ℝ := fun z => disk a z * cos (phase z ξ)
  have hL : Integrable L := by
    have hc : Continuous (fun z : ℂ => cos (phase z ξ)) := by unfold phase; fun_prop
    apply Integrable.mul_bdd (disk_int ha) hc.aestronglyMeasurable
    exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using abs_cos_le_one (phase z ξ)
  have hrot (z : ℂ) : L (e z) = disk a z * cos ((2 * π * ‖ξ‖) * z.re) := by
    have H : ⟪e z, ξ⟫_ℝ = ‖ξ‖ * z.re := by
      conv_lhs => rw [← he, e.inner_map_map]
      rw [Complex.inner]
      simp [Complex.mul_re]
    simp only [L, disk, phase, e.norm_map, H, mul_assoc]
  let m := Complex.measurableEquivRealProd
  calc
    _ = ∫ z, L (e z) := (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding L).symm
    _ = ∫ p : ℝ × ℝ, L (e (m.symm p)) :=
      (Complex.volume_preserving_equiv_real_prod.symm.integral_comp m.symm.measurableEmbedding _).symm
    _ = _ := by
      rw [Measure.volume_eq_prod]
      have hP : Integrable (fun p : ℝ × ℝ => L (e (m.symm p))) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ((e.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm).integrable_comp
          hL.aestronglyMeasurable).2 hL
      rw [integral_prod _ hP]
      simp_rw [hrot]
      change (∫ x : ℝ, ∫ y : ℝ,
        disk a (Complex.measurableEquivRealProd.symm (x, y)) * cos (2 * π * ‖ξ‖ * x)) = _
      simp_rw [MeasureTheory.integral_mul_const, (disk_slice ha _).2]
      rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
      rw [← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext x
      by_cases hx : x ∈ Ioo (-a) a <;> simp [hx]

private def diskDeriv (a : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < a then -a / (√(a ^ 2 - ‖z‖ ^ 2)) ^ 3 else 0

private theorem measurable_diskDeriv (a : ℝ) : Measurable (diskDeriv a) := by
  unfold diskDeriv
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
    measurable_const

private theorem disk_deriv {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≠ a) :
    HasDerivAt (fun s => disk s z) (diskDeriv a z) a := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hh : 0 < a ^ 2 - ‖z‖ ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + ‖z‖ by positivity)]
    have hbase : HasDerivAt (fun s : ℝ => s ^ 2 - ‖z‖ ^ 2) (2 * a) a := by
      simpa [Pi.pow_apply] using (((hasDerivAt_id a).pow 2).sub_const (‖z‖ ^ 2))
    have hd := hbase.sqrt hh.ne'
    have hroot := Real.sqrt_ne_zero'.2 hh
    let d := √(a ^ 2 - ‖z‖ ^ 2)
    have h₀ : d ≠ 0 := hroot
    have H := hd.inv hroot
    change HasDerivAt (fun s : ℝ => (√(s ^ 2 - ‖z‖ ^ 2))⁻¹)
      (-(2 * a / (2 * d)) / d ^ 2) a at H
    have he : -(2 * a / (2 * d)) / d ^ 2 = -a / d ^ 3 := by
      field_simp [h₀]
    rw [he] at H
    rw [diskDeriv, if_pos h]
    have H' : HasDerivAt (fun s : ℝ => (√(s ^ 2 - ‖z‖ ^ 2))⁻¹)
        (-a / (√(a ^ 2 - ‖z‖ ^ 2)) ^ 3) a := H
    apply H'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [disk, hy]
  · rw [diskDeriv, if_neg (not_lt.mpr h.le)]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [disk, not_lt.mpr hy.le]

private theorem disk_pair {g W : ℂ → ℝ} (hW : Continuous W) (hWi : Integrable W)
    (hg : ∀ z, g z = ∫ ξ, Real.cos (phase z ξ) * W ξ)
    {a : ℝ} (ha : 0 < a) :
    (∫ z, disk a z * g z) =
      2 * π * (∫ ξ, (∫ x in 0..a, Real.cos ((2 * π * ‖ξ‖) * x)) * W ξ) := by
  let F : ℂ → ℂ → ℝ := fun z ξ => disk a z * (Real.cos (phase z ξ) * W ξ)
  have hc : Continuous (fun p : ℂ × ℂ => Real.cos (phase p.1 p.2)) := by
    unfold phase
    fun_prop
  have h₁ : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply ((disk_int ha).norm.mul_prod hWi.norm).mono'
    · unfold F Function.uncurry
      exact (((measurable_disk a).comp measurable_fst).mul
        (hc.measurable.mul (hW.measurable.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards with p
      change ‖disk a p.1 * (Real.cos (phase p.1 p.2) * W p.2)‖ ≤ ‖disk a p.1‖ * ‖W p.2‖
      simp only [norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        simpa [Real.norm_eq_abs] using abs_cos_le_one (phase p.1 p.2))
  calc
    _ = ∫ z, ∫ ξ, F z ξ := by simp_rw [hg, F, MeasureTheory.integral_const_mul]
    _ = ∫ ξ, ∫ z, F z ξ := integral_integral_swap h₁
    _ = _ := by
      simp_rw [F, ← mul_assoc, MeasureTheory.integral_mul_const, disk_cos ha]
      have hcos (b : ℝ) : (∫ x in -a..a, Real.cos (b * x)) =
           2 * (∫ x in 0..a, Real.cos (b * x)) := by
        have hc' : Continuous (fun x : ℝ => Real.cos (b * x)) := by fun_prop
        have hsym : (∫ x in -a..0, Real.cos (b * x)) =
            ∫ x in 0..a, Real.cos (b * x) := by
          simpa [mul_neg] using (intervalIntegral.integral_comp_neg
            (a := 0) (b := a) (fun x => Real.cos (b * x))).symm
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc'.intervalIntegrable (-a) 0) (hc'.intervalIntegrable 0 a), hsym, two_mul]
      simp_rw [hcos, ← mul_assoc, mul_comm π 2, mul_assoc, MeasureTheory.integral_const_mul]

private theorem wave_pair {g W : ℂ → ℝ}
    (hgc : Continuous g) (hgi : Integrable g) (hWc : Continuous W) (hWi : Integrable W)
    (hspec : ∀ z, g z = ∫ ξ, Real.cos (phase z ξ) * W ξ)
    {a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ)
    (hgap : ∀ z, g z ≠ 0 → δ ≤ |‖z‖ - a|) :
    (∫ z, diskDeriv a z * g z) =
      2 * π * (∫ ξ, Real.cos ((2 * π * ‖ξ‖) * a) * W ξ) ∧
      Integrable (fun z => diskDeriv a z * g z) := by
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  let C := (a + 1) / (√(δ / 4)) ^ 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD (s : ℝ) (hs : s ∈ ball a ε) : |s - a| < ε := by
    simpa [Real.dist_eq] using mem_ball.1 hs
  have hL (s : ℝ) (hs : s ∈ ball a ε) : |s - a| < 1 / 2 :=
    (hD s hs).trans_le (min_le_right _ _)
  have hR (s : ℝ) (hs : s ∈ ball a ε) : |s - a| < δ / 2 :=
    (hD s hs).trans_le (min_le_left _ _)
  have hS (s : ℝ) (hs : s ∈ ball a ε) : 0 < s := by
    linarith [(abs_lt.mp (hL s hs)).1]
  have hsep (z : ℂ) (hz : g z ≠ 0) (s : ℝ) (hs : s ∈ ball a ε) :
      ‖z‖ ≤ a - δ ∧ ‖z‖ < s ∨ s < ‖z‖ := by
    have hg := le_abs.mp (hgap z hz)
    have hh := abs_lt.mp (hR s hs)
    rcases hg with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl ⟨by linarith, by linarith⟩
  let F : ℝ → ℂ → ℝ := fun s z => disk s z * g z
  let F' : ℝ → ℂ → ℝ := fun s z => diskDeriv s z * g z
  have hFa : Integrable (F a) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, ‖g z‖ ≤ M := by
      refine ⟨∫ ξ, ‖W ξ‖, fun z => ?_⟩
      rw [hspec]
      refine norm_integral_le_of_norm_le hWi.norm ?_
      filter_upwards with ξ
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
    exact (disk_int (by linarith)).mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hM)
  have hbound (z : ℂ) (s : ℝ) (hs : s ∈ ball a ε) : ‖F' s z‖ ≤ C * ‖g z‖ := by
    by_cases hz : g z = 0
    · simp [F', hz]
    · rcases hsep z hz s hs with h | h
      · have hk : δ / 4 ≤ s ^ 2 - ‖z‖ ^ 2 := by
          have hA : δ / 2 ≤ s - ‖z‖ := by linarith [(abs_lt.mp (hR s hs)).1, h.1]
          have hB : 1 / 2 ≤ s + ‖z‖ := by
            linarith [(abs_lt.mp (hL s hs)).1, norm_nonneg z]
          nlinarith [mul_le_mul hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr h.2.le)]
        have hn : s ≤ a + 1 := by linarith [(abs_lt.mp (hL s hs)).2]
        unfold F' diskDeriv
        rw [if_pos h.2, norm_mul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (hS s hs),
          abs_of_nonneg (by positivity : 0 ≤ (√(s ^ 2 - ‖z‖ ^ 2)) ^ 3)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [C]
        exact div_le_div₀ (by linarith : 0 ≤ a + 1) hn (by positivity)
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hk) _)
      · simpa [F', diskDeriv, not_lt.mpr h.le] using mul_nonneg hC (abs_nonneg (g z))
  have hdiff (z : ℂ) (s : ℝ) (hs : s ∈ ball a ε) : HasDerivAt (F · z) (F' s z) s := by
    by_cases hz : g z = 0
    · simpa [F, F', hz] using hasDerivAt_const s (0 : ℝ)
    · have hne : ‖z‖ ≠ s := (hsep z hz s hs).elim (fun h => h.2.ne) (fun h => h.ne')
      exact (disk_deriv (hS s hs) hne).mul_const (g z)
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a hε)
    (Eventually.of_forall fun s => ((measurable_disk s).mul hgc.measurable).aestronglyMeasurable)
    hFa ((measurable_diskDeriv a).mul hgc.measurable).aestronglyMeasurable
    (Eventually.of_forall hbound) (hgi.norm.const_mul C)
    (Eventually.of_forall hdiff)
  let L : ℝ → ℂ → ℝ := fun s ξ => (∫ x in 0..s, Real.cos ((2 * π * ‖ξ‖) * x)) * W ξ
  let L' : ℝ → ℂ → ℝ := fun s ξ => Real.cos ((2 * π * ‖ξ‖) * s) * W ξ
  have hLc (s : ℝ) : Continuous (L s) := by
    apply Continuous.mul _ hWc
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hLi : Integrable (L a) := by
    have hc : Continuous (fun ξ : ℂ => ∫ x in 0..a, Real.cos ((2 * π * ‖ξ‖) * x)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    apply hWi.bdd_mul hc.aestronglyMeasurable (c := a)
    filter_upwards with ξ
    simpa [abs_of_nonneg (by linarith : 0 ≤ a)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := a) (C := 1) (f := fun x => Real.cos ((2 * π * ‖ξ‖) * x))
        (fun x _ => by simpa [Real.norm_eq_abs] using abs_cos_le_one ((2 * π * ‖ξ‖) * x)))
  have hLdiff (ξ : ℂ) (s : ℝ) : HasDerivAt (L · ξ) (L' s ξ) s := by
    have hc : Continuous (fun x : ℝ => Real.cos ((2 * π * ‖ξ‖) * x)) := by fun_prop
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).mul_const _
  have hL' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show (Set.univ : Set ℝ) ∈ 𝓝 a by simp)
    (Eventually.of_forall fun s => (hLc s).aestronglyMeasurable) hLi
    ((by fun_prop : Continuous (fun ξ : ℂ => Real.cos ((2 * π * ‖ξ‖) * a) * W ξ)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      change |Real.cos ((2 * π * ‖ξ‖) * s) * W ξ| ≤ |W ξ|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    hWi.norm (Eventually.of_forall fun ξ s _ => hLdiff ξ s)
  have hEq : (fun s => 2 * π * ∫ ξ, L s ξ) =ᶠ[𝓝 a] fun s => ∫ z, F s z := by
    filter_upwards [eventually_gt_nhds (show 0 < a by linarith)] with s hs
    exact (disk_pair hWc hWi hspec hs).symm
  exact ⟨hF.2.unique ((hL'.2.const_mul _).congr_of_eventuallyEq hEq.symm), hF.1⟩

private theorem cos_square (b : ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      Real.cos (b * |(i : ℝ) - (j : ℝ)|) := by
  let e (i : ℕ) : ℂ := Complex.exp (↑(b * i) * Complex.I)
  let S : ℂ := ∑ i ∈ Finset.range N, e i
  have H (i j : ℕ) :
      (e i * conj (e j)).re = Real.cos (b * |(i : ℝ) - (j : ℝ)|) := by
    have H' : e i * conj (e j) = Complex.exp (↑(b * ((i : ℝ) - j)) * Complex.I) := by
      unfold e
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      push_cast
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [H', Complex.exp_ofReal_mul_I_re]
    rcases le_total (j : ℝ) i with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), mul_neg, Real.cos_neg]
  have hS : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, e i * conj (e j)) =
      S * conj S := by
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [← H, ← Complex.re_sum, hS, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem abs_cast_sub (i j : ℕ) :
    |(i : ℝ) - (j : ℝ)| = (max (i - j) (j - i) : ℕ) := by
  rcases le_total j i with h | h
  · have hh : (j : ℝ) ≤ i := by exact_mod_cast h
    simp [abs_of_nonneg (sub_nonneg.mpr hh), Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
  · have hh : (i : ℝ) ≤ j := by exact_mod_cast h
    simp [abs_of_nonpos (sub_nonpos.mpr hh), Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

private theorem diskDeriv_nonpos {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : diskDeriv a z ≤ 0 := by
  unfold diskDeriv
  split <;> first | exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity) | rfl

private theorem diskDeriv_near {r : ℝ} (hr : 1 ≤ r) {z : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hl : ‖z‖ < (n : ℝ)) (hu : (n : ℝ) ≤ ‖z‖ + 1) (hz : ‖z‖ ≤ 2 * r) :
    diskDeriv (n : ℝ) z ≤ -(1 / (6 * √r)) := by
  let d := √((n : ℝ) ^ 2 - ‖z‖ ^ 2)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ 2 - ‖z‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < (n : ℝ) + ‖z‖ by positivity)]
  have hd : 0 < d := Real.sqrt_pos.2 hpos
  have hd2 : d ^ 2 = (n : ℝ) ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
  have hdn : d ^ 2 ≤ 2 * (n : ℝ) := by
    nlinarith [mul_le_mul (show (n : ℝ) - ‖z‖ ≤ 1 by linarith)
      (show (n : ℝ) + ‖z‖ ≤ 2 * n by linarith) (by positivity)
      (show 0 ≤ (1 : ℝ) by norm_num)]
  have hds : d ≤ 3 * √r := by
    have hu₂ : 2 * (n : ℝ) ≤ (3 * √r) ^ 2 := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ r by linarith), hu, hz, hr]
    exact (sq_le_sq₀ hd.le (by positivity)).1 (hdn.trans hu₂)
  rw [diskDeriv, if_pos hl]
  rw [neg_div]
  change -((n : ℝ) / d ^ 3) ≤ -(1 / (6 * √r))
  apply neg_le_neg
  apply (div_le_div_iff₀ (by positivity : 0 < 6 * √r) (by positivity : 0 < d ^ 3)).2
  have hh := mul_le_mul hdn hds hd.le (show 0 ≤ 2 * (n : ℝ) by positivity)
  nlinarith only [hh]

private theorem smooth_bound {r : ℝ} (hr : 1 ≤ r) (f : 𝓢(ℂ, ℝ))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfr : ∀ x, f x ≠ 0 → x ∈ ball 0 r)
    {N : ℕ} (hN : 2 * r + 1 ≤ (N : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x y, f x ≠ 0 → f y ≠ 0 →
      ∀ i : Fin (2 * N), δ ≤ |dist x y - ((i : ℕ) + 1 : ℝ)|) :
    (∫ x, f x) ≤ 24 * π * √r := by
  classical
  let g := corr f
  obtain ⟨W, hWc, hWi, hWn, hspec⟩ := corr_spectrum f
  have hgint : Integrable g := by
    let F : 𝓢(ℂ, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg (E := ℂ) ℝ).toContinuousLinearEquiv f
    have hF (x : ℂ) : F x = f (-x) := rfl
    have heq : g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] F := by
      funext z
      simp [g, corr, convolution_def, hF]
    rw [heq]
    exact f.integrable.integrable_convolution _ F.integrable
  have hgc : Continuous g := by
    let F : 𝓢(ℂ, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg (E := ℂ) ℝ).toContinuousLinearEquiv f
    have hF (x : ℂ) : F x = f (-x) := rfl
    have heq : g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] F := by
      funext z
      simp [g, corr, convolution_def, hF]
    rw [heq]
    refine BddAbove.continuous_convolution_right_of_integrable _ ?_ f.integrable F.continuous
    exact ⟨SchwartzMap.seminorm ℝ 0 0 F, fun _ ⟨x, hx⟩ => hx ▸ SchwartzMap.norm_le_seminorm ℝ F x⟩
  have hgn (z : ℂ) : 0 ≤ g z := integral_nonneg (fun x => mul_nonneg (hf x).1 (hf (x - z)).1)
  have hdist (x z : ℂ) : dist x (x - z) = ‖z‖ := by
    rw [dist_eq_norm, sub_sub_cancel]
  have hgr (z : ℂ) (hz : g z ≠ 0) : ‖z‖ ≤ 2 * r := by
    by_contra! h
    apply hz
    unfold g corr
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_contra! hx
    have hx₁ := mem_ball.1 (hfr x (left_ne_zero_of_mul hx))
    have hx₂ := mem_ball.1 (hfr (x - z) (right_ne_zero_of_mul hx))
    have hh := dist_triangle_right x (x - z) 0
    rw [hdist] at hh
    linarith
  have hgap (z : ℂ) (hz : g z ≠ 0) (i : Fin (2 * N)) :
      δ ≤ |‖z‖ - ((i : ℕ) + 1 : ℝ)| := by
    by_contra! h
    apply hz
    unfold g corr
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_contra! hx
    have hh := hsep x (x - z) (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) i
    rw [hdist] at hh
    linarith
  let B := Finset.range (2 * N)
  let k (i j : ℕ) := max (i - j) (j - i)
  let D (i j : ℕ) (z : ℂ) := if i = j then 0 else diskDeriv (k i j : ℝ) z * g z
  let C (i j : ℕ) (ξ : ℂ) := Real.cos ((2 * π * ‖ξ‖) * |(i : ℝ) - (j : ℝ)|) * W ξ
  have hC (i j : ℕ) : Integrable (C i j) :=
    hWi.bdd_mul ((by fun_prop : Continuous
      (fun ξ : ℂ => Real.cos ((2 * π * ‖ξ‖) * |(i : ℝ) - (j : ℝ)|))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using abs_cos_le_one _)
  have hcoeff (i j : ℕ) (hi : i ∈ B) (hj : j ∈ B) :
      Integrable (D i j) ∧ (∫ z, D i j z) =
        2 * π * (∫ ξ, C i j ξ) - (if i = j then 2 * π * g 0 else 0) := by
    by_cases h : i = j
    · subst j
      have hzero : (∫ ξ, W ξ) = g 0 := by simpa [phase] using (hspec 0).symm
      simp [D, C, hzero]
    · have h₁ : 1 ≤ k i j := by dsimp [k]; omega
      have h₂ : k i j ≤ 2 * N := by
        have hI := Finset.mem_range.mp hi
        have hJ := Finset.mem_range.mp hj
        dsimp [k]; omega
      let q : Fin (2 * N) := ⟨k i j - 1, by omega⟩
      have hq : (q : ℕ) + 1 = k i j := by dsimp [q]; omega
      have hG (z : ℂ) (hz : g z ≠ 0) : δ ≤ |‖z‖ - (k i j : ℝ)| := by
        have hh := hgap z hz q
        rw [← Nat.cast_one, ← Nat.cast_add, hq] at hh
        exact hh
      obtain ⟨he, hi⟩ := wave_pair hgc hgint hWc hWi hspec
        (show (1 : ℝ) ≤ (k i j : ℝ) by exact_mod_cast h₁) hδ hG
      refine ⟨by simpa [D, h] using hi, ?_⟩
      simp only [D, h, if_false, sub_zero, C, abs_cast_sub]
      exact he
  have hpos : 0 ≤ ∫ ξ, ∑ i ∈ B, ∑ j ∈ B, C i j ξ := by
    apply integral_nonneg
    intro ξ
    simp_rw [C, ← Finset.sum_mul]
    exact mul_nonneg (cos_square (2 * π * ‖ξ‖) (2 * N)) (hWn ξ)
  have htotal :
      (∫ z, ∑ i ∈ B, ∑ j ∈ B, D i j z) =
        2 * π * (∫ ξ, ∑ i ∈ B, ∑ j ∈ B, C i j ξ) - (2 * (N : ℝ)) * (2 * π * g 0) := by
    have hDsum : (∫ z, ∑ i ∈ B, ∑ j ∈ B, D i j z) =
        ∑ i ∈ B, ∑ j ∈ B, ∫ z, D i j z := by
      rw [integral_finsetSum B (fun i hi => integrable_finsetSum _ fun j hj => (hcoeff i j hi hj).1)]
      exact Finset.sum_congr rfl fun i hi =>
        integral_finsetSum B fun j hj => (hcoeff i j hi hj).1
    have hCsum : (∫ ξ, ∑ i ∈ B, ∑ j ∈ B, C i j ξ) =
        ∑ i ∈ B, ∑ j ∈ B, ∫ ξ, C i j ξ := by
      rw [integral_finsetSum B (fun i _ => integrable_finsetSum _ fun j _ => hC i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum B fun j _ => hC i j
    rw [hDsum, hCsum]
    calc
      _ = ∑ i ∈ B, ∑ j ∈ B, (2 * π * (∫ ξ, C i j ξ) - (if i = j then 2 * π * g 0 else 0)) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => (hcoeff i j hi hj).2
      _ = _ := by
        have hI (i : ℕ) (hi : i ∈ B) :
            (∑ j ∈ B, if i = j then 2 * π * g 0 else 0) = 2 * π * g 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · intro h
            exact (h hi).elim
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show (∑ i ∈ B, ∑ j ∈ B, if i = j then 2 * π * g 0 else 0) =
            (2 * (N : ℝ)) * (2 * π * g 0) by
          rw [Finset.sum_congr rfl hI]
          simp [B, nsmul_eq_mul]]
  have hneg (z : ℂ) : (∑ i ∈ B, ∑ j ∈ B, D i j z) ≤
      -(N : ℝ) / (6 * √r) * g z := by
    by_cases hz : g z = 0
    · simp [D, hz]
    have hAll (i j : ℕ) : D i j z ≤ 0 := by
      unfold D
      split
      · rfl
      · exact mul_nonpos_of_nonpos_of_nonneg (diskDeriv_nonpos (Nat.cast_nonneg _) _) (hgn z)
    let n := ⌊‖z‖⌋₊ + 1
    have hn : 1 ≤ n := by omega
    have hnlo : ‖z‖ < (n : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one ‖z‖
    have hnhi : (n : ℝ) ≤ ‖z‖ + 1 := by
      have := Nat.floor_le (norm_nonneg z)
      simpa [n] using add_le_add_right this 1
    have hnN : n ≤ N := by
      have h : (n : ℝ) ≤ N := by linarith only [hnhi, hgr z hz, hN]
      exact_mod_cast h
    have hrow (i : ℕ) (hi : i ∈ Finset.range N) : (∑ j ∈ B, D i j z) ≤
        -(1 / (6 * √r)) * g z := by
      have hii := Finset.mem_range.mp hi
      have hj : i + n ∈ B := Finset.mem_range.mpr (by omega)
      have hd : D i (i + n) z = diskDeriv (n : ℝ) z * g z := by
        unfold D k
        rw [if_neg (by omega : i ≠ i + n)]
        rw [show max (i - (i + n)) (i + n - i) = n by omega]
      calc
        _ ≤ D i (i + n) z := by
          have hh := Finset.sum_erase_add B (fun j => D i j z) hj
          linarith [Finset.sum_nonpos (s := B.erase (i + n)) (fun j _ => hAll i j)]
        _ ≤ _ := by
          rw [hd]
          exact mul_le_mul_of_nonneg_right (diskDeriv_near hr hn hnlo hnhi (hgr z hz)) (hgn z)
    have hNsub : Finset.range N ⊆ B := Finset.range_mono (by omega)
    calc
      _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ B, D i j z := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => -(∑ j ∈ B, D i j z)) hNsub
          (fun i _ _ => neg_nonneg.mpr (Finset.sum_nonpos fun j _ => hAll i j))
        simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using h
      _ ≤ ∑ _i ∈ Finset.range N, -(1 / (6 * √r)) * g z := Finset.sum_le_sum hrow
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hI := integral_mono
    (integrable_finsetSum B fun i hi => integrable_finsetSum B fun j hj => (hcoeff i j hi hj).1)
    (hgint.const_mul (-(N : ℝ) / (6 * √r))) hneg
  rw [htotal, MeasureTheory.integral_const_mul, show (∫ z, g z) = (∫ x, f x) ^ 2 from int_corr f] at hI
  have hmass0 : 0 ≤ ∫ x, f x := integral_nonneg fun x => (hf x).1
  have hg₀ : g 0 ≤ ∫ x, f x := by
    unfold g corr
    simp only [sub_zero]
    apply integral_mono (f.integrable.mul_bdd f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2))
      f.integrable
    exact fun x => mul_le_of_le_one_right (hf x).1 (hf x).2
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : 0 < 6 * √r := by positivity
  have hh : (∫ x, f x) ^ 2 ≤ (24 * π * √r) * ∫ x, f x := by
    have hp := mul_nonneg (show 0 ≤ 2 * π by positivity) hpos
    have hgg := mul_le_mul_of_nonneg_left hg₀
      (show 0 ≤ 2 * (N : ℝ) * (2 * π) by positivity)
    rw [neg_div, neg_mul] at hI
    have hle : (N : ℝ) / (6 * √r) * (∫ x, f x) ^ 2 ≤
        2 * (N : ℝ) * (2 * π) * ∫ x, f x := by linarith only [hI, hp, hgg]
    have ht := (div_le_iff₀ hs).1 (show (N : ℝ) * (∫ x, f x) ^ 2 / (6 * √r) ≤ _ by
      simpa [div_mul_eq_mul_div] using hle)
    apply le_of_mul_le_mul_left _ hNpos
    linarith only [ht]
  by_contra! H
  have hmass : 0 < ∫ x, f x := (show 0 ≤ 24 * π * √r by positivity).trans_lt H
  nlinarith only [hh, mul_pos hmass (sub_pos.mpr H)]

private theorem upper_complex (r : ℝ) (hr : 1 ≤ r) (A : Set ℂ)
    (hA : MeasurableSet A) (hAr : A ⊆ ball 0 r)
    (hAd : ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → dist x y ≠ n) :
    volume A ≤ ENNReal.ofReal (24 * Real.pi * √r) := by
  rw [hA.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  by_cases hn : K.Nonempty
  · let N := ⌈2 * r + 1⌉₊
    obtain ⟨f, δ, hδ, hfone, hf, hfr, hsep⟩ :=
      compact_bump hK hn (hKA.trans hAr) (2 * N)
        (fun x hx y hy => hAd x (hKA hx) y (hKA hy))
    have hbound := smooth_bound hr f hf hfr (Nat.le_ceil _) hδ hsep
    have hle : (volume K).toReal ≤ ∫ x, f x := by
      have hKi : Integrable (K.indicator fun (_ : ℂ) => (1 : ℝ)) :=
        (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_ne_top)
      have hc := integral_mono hKi f.integrable (fun x => by
        by_cases hx : x ∈ K <;> simp [hx, hfone, (hf x).1])
      simpa [integral_indicator hK.measurableSet, setIntegral_const, Measure.real] using hc
    exact ENNReal.ofReal_toReal (hK.measure_ne_top (μ := volume)) ▸ ENNReal.ofReal_le_ofReal (hle.trans hbound)
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

theorem bound :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → S_erdos_953.maxMeasure r ≤ ENNReal.ofReal (C * √r) := by
  refine ⟨24 * Real.pi, fun r hr => iSup_le fun A => iSup_le fun hA => ?_⟩
  let e := Complex.orthonormalBasisOneI.repr
  let U := e ⁻¹' A
  have hUm : MeasurableSet U := e.continuous.measurable hA.1
  have hUr : U ⊆ ball 0 r := by
    intro z hz
    simpa [U, mem_ball, dist_zero_right, e.norm_map] using hA.2.1 hz
  have hUd (x : ℂ) (hx : x ∈ U) (y : ℂ) (hy : y ∈ U) (n : ℕ) (hn : 0 < n) :
      dist x y ≠ (n : ℝ) := by
    intro h
    have hxy : e x ≠ e y := by
      intro he
      have hxye := e.injective he
      rw [hxye, dist_self] at h
      exact (Nat.cast_pos.mpr hn).ne' h.symm
    exact hA.2.2 (e x) hx (e y) hy hxy (n : ℤ) (by simpa [e.isometry.dist_eq] using h)
  rw [← e.measurePreserving.measure_preimage hA.1.nullMeasurableSet]
  exact upper_complex r hr U hUm hUr hUd

end Upper

end OMA.Erdos953

theorem OMA.solution : type_of% @OMA.S_erdos_953.main :=
  ⟨OMA.Erdos953.Upper.bound, OMA.Erdos953.Lower.bound⟩
