import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.H2Proof

open scoped BigOperators
open Matrix

private def Dterm (K J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) : ℝ :=
  K i l * J j k + J i l * K j k - (K j l * J i k + J j l * K i k) -
    2 * (K i j * J k l + J i j * K k l)

private lemma Dterm_symm (K J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) :
    Dterm K J i j k l = Dterm J K i j k l := by
  simp only [Dterm]; ring

private lemma skew_entry {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) (i j : Fin 8) :
    X j i = -X i j := by
  simpa using congrFun (congrFun hX i) j

private lemma skew_entry' {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) (i j : Fin 8) :
    X i j = -X j i := by
  have := skew_entry hX i j; linarith

private lemma skew_dot {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) (u v : Fin 8 → ℝ) :
    u ⬝ᵥ X *ᵥ v = -(v ⬝ᵥ X *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

private lemma skew_self_dot {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X)
    (u : Fin 8 → ℝ) : u ⬝ᵥ X *ᵥ u = 0 := by
  linarith [skew_dot hX u u]

private lemma trace_eq_zero_of_anticomm {J X : Matrix (Fin 8) (Fin 8) ℝ} (hJJ : J * J = -1)
    (h : J * X = -(X * J)) : Matrix.trace X = 0 := by
  have h1 : Matrix.trace (J * X * J) = Matrix.trace (J * J * X) := by
    rw [Matrix.trace_mul_comm (J * X) J, ← mul_assoc]
  rw [h, neg_mul, mul_assoc, hJJ, mul_neg, mul_one, Matrix.trace_neg,
    Matrix.trace_neg, neg_neg, neg_mul, one_mul, Matrix.trace_neg] at h1
  linarith

private lemma trace_skew_zero {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) :
    Matrix.trace X = 0 := by
  have h : Matrix.trace X.transpose = Matrix.trace X := Matrix.trace_transpose X
  rw [hX, Matrix.trace_neg] at h
  linarith

private lemma trace_mul_skew_self {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X)
    (hXX : X * X = -1) : Matrix.trace (X.transpose * X) = 8 := by
  rw [hX, neg_mul, hXX, neg_neg, Matrix.trace_one]
  norm_num

private lemma frob_nonneg (X : Matrix (Fin 8) (Fin 8) ℝ) :
    0 ≤ Matrix.trace (X.transpose * X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X j i)

private lemma eq_zero_of_frob_zero {X : Matrix (Fin 8) (Fin 8) ℝ}
    (h : Matrix.trace (X.transpose * X) = 0) : X = 0 := by
  ext i j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
  have h1 : ∀ a ∈ (Finset.univ : Finset (Fin 8)),
      0 ≤ ∑ b : Fin 8, X b a * X b a := fun a _ =>
    Finset.sum_nonneg fun b _ => mul_self_nonneg (X b a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h j (Finset.mem_univ j)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (X b j)).mp h2 i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h3

private def Lz : Fin 3 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 1 => -1 | 0, 1, 0 => 1 | 0, 2, 3 => 1 | 0, 3, 2 => -1
  | 1, 0, 2 => -1 | 1, 1, 3 => -1 | 1, 2, 0 => 1 | 1, 3, 1 => 1
  | 2, 0, 3 => -1 | 2, 1, 2 => 1 | 2, 2, 1 => -1 | 2, 3, 0 => 1
  | _, _, _ => 0

private def Lmz (a : Fin 3) (i j : Fin 4) : ℤ :=
  if a = 2 then -Lz a i j else Lz a i j

private def Bz : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, 0, 0 => 1 | 0, 1, 1 => -1 | 0, 2, 2 => -1 | 0, 3, 3 => 1
  | 1, 0, 1 => 1 | 1, 1, 0 => 1 | 1, 2, 3 => -1 | 1, 3, 2 => -1
  | 2, 0, 2 => 1 | 2, 1, 3 => 1 | 2, 2, 0 => 1 | 2, 3, 1 => 1
  | 3, 0, 3 => -1 | 3, 1, 2 => 1 | 3, 2, 1 => -1 | 3, 3, 0 => 1
  | _, _, _ => 0

private def Mz (s : Fin 7) (i j : Fin 8) : ℤ :=
  if hs : s.val < 3 then
    let a : Fin 3 := ⟨s.val, hs⟩
    if hi : i.val < 4 then
      if hj : j.val < 4 then Lz a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 4 then 0 else Lmz a ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
  else
    let a : Fin 4 := ⟨s.val - 3, by omega⟩
    if hi : i.val < 4 then
      if hj : j.val < 4 then 0 else -Bz a ⟨j.val - 4, by omega⟩ ⟨i.val, hi⟩
    else
      if hj : j.val < 4 then Bz a ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩ else 0

private def M (s : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => (Mz s i j : ℝ)

private def Lr (a : Fin 3) (i j : Fin 4) : ℝ := (Lz a i j : ℝ)
private def Lmr (a : Fin 3) (i j : Fin 4) : ℝ := (Lmz a i j : ℝ)
private def Br (a : Fin 4) (i j : Fin 4) : ℝ := (Bz a i j : ℝ)

private lemma Lz_skew : ∀ (a : Fin 3) (i j : Fin 4), Lz a j i = -Lz a i j := by decide
private lemma Lmz_skew : ∀ (a : Fin 3) (i j : Fin 4), Lmz a j i = -Lmz a i j := by decide

private lemma Lz_mul : ∀ (a b : Fin 3) (i j : Fin 4),
    (Lz a i 0 * Lz b 0 j + Lz a i 1 * Lz b 1 j + Lz a i 2 * Lz b 2 j + Lz a i 3 * Lz b 3 j) =
      if a = b then (if i = j then -1 else 0)
      else -(Lz b i 0 * Lz a 0 j + Lz b i 1 * Lz a 1 j + Lz b i 2 * Lz a 2 j + Lz b i 3 * Lz a 3 j) := by
  decide

private lemma Lmz_mul : ∀ (a b : Fin 3) (i j : Fin 4),
    (Lmz a i 0 * Lmz b 0 j + Lmz a i 1 * Lmz b 1 j + Lmz a i 2 * Lmz b 2 j + Lmz a i 3 * Lmz b 3 j) =
      if a = b then (if i = j then -1 else 0)
      else -(Lmz b i 0 * Lmz a 0 j + Lmz b i 1 * Lmz a 1 j + Lmz b i 2 * Lmz a 2 j + Lmz b i 3 * Lmz a 3 j) := by
  decide

private lemma Bz_orth : ∀ (a b : Fin 4) (i j : Fin 4),
    (Bz a 0 i * Bz b 0 j + Bz a 1 i * Bz b 1 j + Bz a 2 i * Bz b 2 j + Bz a 3 i * Bz b 3 j) +
    (Bz b 0 i * Bz a 0 j + Bz b 1 i * Bz a 1 j + Bz b 2 i * Bz a 2 j + Bz b 3 i * Bz a 3 j) =
      if a = b then (if i = j then 2 else 0) else 0 := by
  decide

private lemma Bz_orth' : ∀ (a b : Fin 4) (i j : Fin 4),
    (Bz a i 0 * Bz b j 0 + Bz a i 1 * Bz b j 1 + Bz a i 2 * Bz b j 2 + Bz a i 3 * Bz b j 3) +
    (Bz b i 0 * Bz a j 0 + Bz b i 1 * Bz a j 1 + Bz b i 2 * Bz a j 2 + Bz b i 3 * Bz a j 3) =
      if a = b then (if i = j then 2 else 0) else 0 := by
  decide

private lemma Bz_anticomm : ∀ (a : Fin 4) (t : Fin 3) (i j : Fin 4),
    (Bz a i 0 * Lz t 0 j + Bz a i 1 * Lz t 1 j + Bz a i 2 * Lz t 2 j + Bz a i 3 * Lz t 3 j) +
    (Lmz t i 0 * Bz a 0 j + Lmz t i 1 * Bz a 1 j + Lmz t i 2 * Bz a 2 j + Lmz t i 3 * Bz a 3 j) = 0 := by
  decide

private lemma Bz_anticomm' : ∀ (a : Fin 4) (t : Fin 3) (i j : Fin 4),
    (Bz a 0 i * Lmz t 0 j + Bz a 1 i * Lmz t 1 j + Bz a 2 i * Lmz t 2 j + Bz a 3 i * Lmz t 3 j) +
    (Lz t i 0 * Bz a j 0 + Lz t i 1 * Bz a j 1 + Lz t i 2 * Bz a j 2 + Lz t i 3 * Bz a j 3) = 0 := by
  decide

private lemma R_block_LL : ∀ (i j k l : Fin 4),
    (Lz 0 i l * Lz 0 j k + Lz 1 i l * Lz 1 j k + Lz 2 i l * Lz 2 j k) -
    (Lz 0 j l * Lz 0 i k + Lz 1 j l * Lz 1 i k + Lz 2 j l * Lz 2 i k) -
    2 * (Lz 0 i j * Lz 0 k l + Lz 1 i j * Lz 1 k l + Lz 2 i j * Lz 2 k l) =
    3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
         (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  decide

private lemma R_block_Lm : ∀ (i j k l : Fin 4),
    (Lmz 0 i l * Lmz 0 j k + Lmz 1 i l * Lmz 1 j k + Lmz 2 i l * Lmz 2 j k) -
    (Lmz 0 j l * Lmz 0 i k + Lmz 1 j l * Lmz 1 i k + Lmz 2 j l * Lmz 2 i k) -
    2 * (Lmz 0 i j * Lmz 0 k l + Lmz 1 i j * Lmz 1 k l + Lmz 2 i j * Lmz 2 k l) =
    3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
         (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  decide

private lemma R_block_ppmm : ∀ (i j k l : Fin 4),
    (Bz 0 l i * Bz 0 k j + Bz 1 l i * Bz 1 k j + Bz 2 l i * Bz 2 k j + Bz 3 l i * Bz 3 k j) -
    (Bz 0 l j * Bz 0 k i + Bz 1 l j * Bz 1 k i + Bz 2 l j * Bz 2 k i + Bz 3 l j * Bz 3 k i) -
    2 * (Lz 0 i j * Lmz 0 k l + Lz 1 i j * Lmz 1 k l + Lz 2 i j * Lmz 2 k l) = 0 := by
  decide

private lemma R_block_pmpm : ∀ (i j k l : Fin 4),
    -(Bz 0 l i * Bz 0 j k + Bz 1 l i * Bz 1 j k + Bz 2 l i * Bz 2 j k + Bz 3 l i * Bz 3 j k) -
    (Lz 0 i k * Lmz 0 j l + Lz 1 i k * Lmz 1 j l + Lz 2 i k * Lmz 2 j l) -
    2 * (Bz 0 j i * Bz 0 l k + Bz 1 j i * Bz 1 l k + Bz 2 j i * Bz 2 l k + Bz 3 j i * Bz 3 l k) =
    -3 * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  decide

private lemma M_skew (s : Fin 7) : (M s).transpose = -M s := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, M]
  norm_cast
  unfold Mz
  split_ifs with hs hi hj hj2 hi2 hj3
  · exact Lz_skew ⟨s.val, hs⟩ ⟨i.val, hj⟩ ⟨j.val, hi⟩
  · simp
  · simp
  · exact Lmz_skew ⟨s.val, hs⟩ ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
  · simp
  · ring
  · ring
  · simp

private lemma M_mul_rule (s t : Fin 7) :
    M s * M t + M t * M s = if s = t then -(2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
  ext i j
  have hcast : (∑ k : Fin 8, Mz s i k * Mz t k j) + (∑ k : Fin 8, Mz t i k * Mz s k j) =
      if s = t then (if i = j then -2 else 0) else 0 := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    unfold Mz
    by_cases hs : s.val < 3 <;> by_cases ht : t.val < 3 <;>
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · have h := Lz_mul ⟨s.val, hs⟩ ⟨t.val, ht⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, Fin.mk.injEq, Fin.ext_iff] at h ⊢
      by_cases hst : s.val = t.val <;> by_cases hij : i.val = j.val <;>
        simp [hst, hij] at h ⊢ <;> linarith
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show i ≠ j from fun e => hj (e ▸ hi), ↓reduceIte]; simp
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show i ≠ j from fun e => hi (e.symm ▸ hj), ↓reduceIte]; simp
    · have h := Lmz_mul ⟨s.val, hs⟩ ⟨t.val, ht⟩ ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, Fin.mk.injEq, Fin.ext_iff] at h ⊢
      by_cases hst : s.val = t.val <;> by_cases hij : i.val = j.val
      · simp [hst, hij] at h ⊢; linarith
      · have hij' : i.val - 4 ≠ j.val - 4 := by omega
        simp [hst, hij, hij'] at h ⊢; linarith
      · simp [hst, hij] at h ⊢; linarith
      · simp [hst, hij] at h ⊢; linarith
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => ht (e ▸ hs), ↓reduceIte]; ring
    · have h := Bz_anticomm' ⟨t.val - 3, by omega⟩ ⟨s.val, hs⟩ ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => ht (e ▸ hs), ↓reduceIte] at h ⊢
      change _ = 0; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at ⊢
      dsimp at h ⊢; linarith
    · have h := Bz_anticomm ⟨t.val - 3, by omega⟩ ⟨s.val, hs⟩ ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => ht (e ▸ hs), ↓reduceIte] at h ⊢
      change _ = 0; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at ⊢
      dsimp at h ⊢; linarith
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => ht (e ▸ hs), ↓reduceIte]; ring
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => hs (e.symm ▸ ht), ↓reduceIte]; ring
    · have h := Bz_anticomm' ⟨s.val - 3, by omega⟩ ⟨t.val, ht⟩ ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => hs (e.symm ▸ ht), ↓reduceIte] at h ⊢
      change _ = 0; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at ⊢
      dsimp at h ⊢; linarith
    · have h := Bz_anticomm ⟨s.val - 3, by omega⟩ ⟨t.val, ht⟩ ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => hs (e.symm ▸ ht), ↓reduceIte] at h ⊢
      change _ = 0; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at ⊢
      dsimp at h ⊢; linarith
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show s ≠ t from fun e => hs (e.symm ▸ ht), ↓reduceIte]; ring
    · have hb := Bz_orth ⟨s.val - 3, by omega⟩ ⟨t.val - 3, by omega⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, Fin.mk.injEq, Fin.ext_iff] at hb ⊢
      by_cases hst : s.val = t.val <;> by_cases hij : i.val = j.val
      · simp [hst, hij] at hb ⊢; linarith
      · simp [hst, hij] at hb ⊢; linarith
      · have hst' : s.val - 3 ≠ t.val - 3 := by omega
        simp [hst, hst', hij] at hb ⊢; linarith
      · have hst' : s.val - 3 ≠ t.val - 3 := by omega
        simp [hst, hst', hij] at hb ⊢; linarith
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show i ≠ j from fun e => hj (e ▸ hi), ↓reduceIte]; simp
    · simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide,
        show i ≠ j from fun e => hi (e.symm ▸ hj), ↓reduceIte]; simp
    · have hb := Bz_orth' ⟨s.val - 3, by omega⟩ ⟨t.val - 3, by omega⟩
        ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
      simp only [hs, ht, hi, hj, ↓reduceDIte, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, Fin.mk.injEq, Fin.ext_iff] at hb ⊢
      by_cases hst : s.val = t.val <;> by_cases hij : i.val = j.val
      · simp [hst, hij] at hb ⊢; linarith
      · have hij' : i.val - 4 ≠ j.val - 4 := by omega
        simp [hst, hij, hij'] at hb ⊢; linarith
      · have hst' : s.val - 3 ≠ t.val - 3 := by omega
        simp [hst, hst', hij] at hb ⊢; linarith
      · have hst' : s.val - 3 ≠ t.val - 3 := by omega
        simp [hst, hst', hij] at hb ⊢; linarith
  simp only [Matrix.add_apply, Matrix.mul_apply, M]
  have hr : ((∑ k : Fin 8, Mz s i k * Mz t k j) + (∑ k : Fin 8, Mz t i k * Mz s k j) : ℝ) =
      if s = t then (if i = j then -2 else 0) else 0 := by exact_mod_cast hcast
  by_cases hst : s = t <;> by_cases hij : i = j <;>
    simp [hst, hij, Matrix.one_apply] at hr ⊢ <;> linarith

private lemma M_sq (s : Fin 7) : M s * M s = -1 := by
  have h := M_mul_rule s s
  simp only [↓reduceIte] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
  linarith

private lemma M_anti {s t : Fin 7} (hst : s ≠ t) : M s * M t = -(M t * M s) := by
  have h := M_mul_rule s t
  simp only [hst, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma Lz_012 : ∀ (i j : Fin 4),
    (∑ k : Fin 4, (∑ l : Fin 4, Lz 0 i l * Lz 1 l k) * Lz 2 k j) = if i = j then 1 else 0 := by
  intro i j
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  revert i j; decide

private lemma Lmz_012 : ∀ (i j : Fin 4),
    (∑ k : Fin 4, (∑ l : Fin 4, Lmz 0 i l * Lmz 1 l k) * Lmz 2 k j) = if i = j then -1 else 0 := by
  intro i j
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  revert i j; decide

private lemma M_012_entry (i j : Fin 8) :
    (M 0 * M 1 * M 2) i j = if i.val < 4 then (if i = j then 1 else 0)
      else (if i = j then -1 else 0) := by
  have hz : (∑ k : Fin 8, (∑ l : Fin 8, Mz 0 i l * Mz 1 l k) * Mz 2 k j) =
      if i.val < 4 then (if i = j then 1 else 0) else (if i = j then -1 else 0) := by
    rw [Fin.sum_univ_eight]
    simp only [Fin.sum_univ_eight]
    unfold Mz
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · have h := Lz_012 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [Fin.sum_univ_four] at h
      simp only [Fin.sum_univ_four] at h
      simp only [hi, hj, show (0 : Fin 7).val < 3 by decide, show (1 : Fin 7).val < 3 by decide,
        show (2 : Fin 7).val < 3 by decide, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, ↓reduceDIte, Fin.mk.injEq, Fin.ext_iff] at h ⊢
      by_cases hij : i.val = j.val <;> simp [hij] at h ⊢ <;> linarith
    · simp only [hi, hj, show (0 : Fin 7).val < 3 by decide, show (1 : Fin 7).val < 3 by decide,
        show (2 : Fin 7).val < 3 by decide, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, ↓reduceDIte,
        show i ≠ j from fun e => hj (e ▸ hi), ↓reduceIte]; ring
    · simp only [hi, hj, show (0 : Fin 7).val < 3 by decide, show (1 : Fin 7).val < 3 by decide,
        show (2 : Fin 7).val < 3 by decide, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, ↓reduceDIte,
        show i ≠ j from fun e => hi (e.symm ▸ hj), ↓reduceIte]; ring
    · have h := Lmz_012 ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
      rw [Fin.sum_univ_four] at h
      simp only [Fin.sum_univ_four] at h
      have hij : (i.val - 4 = j.val - 4) ↔ i.val = j.val := by omega
      simp only [hi, hj, show (0 : Fin 7).val < 3 by decide, show (1 : Fin 7).val < 3 by decide,
        show (2 : Fin 7).val < 3 by decide, show (0 : Fin 8).val < 4 by decide,
        show (1 : Fin 8).val < 4 by decide, show (2 : Fin 8).val < 4 by decide,
        show (3 : Fin 8).val < 4 by decide, show ¬(4 : Fin 8).val < 4 by decide,
        show ¬(5 : Fin 8).val < 4 by decide, show ¬(6 : Fin 8).val < 4 by decide,
        show ¬(7 : Fin 8).val < 4 by decide, ↓reduceDIte, Fin.mk.injEq, Fin.ext_iff, hij] at h ⊢
      by_cases hij' : i.val = j.val <;> simp [hij'] at h ⊢ <;> linarith
  simp only [Matrix.mul_apply, M]
  have hr : ((∑ k : Fin 8, (∑ l : Fin 8, Mz 0 i l * Mz 1 l k) * Mz 2 k j) : ℝ) =
      if i.val < 4 then (if i = j then 1 else 0) else (if i = j then -1 else 0) := by
    exact_mod_cast hz
  convert hr using 1
  push_cast
  rfl

private lemma R_sum_M_int (i j k l : Fin 8) :
    ∑ s : Fin 7, (Mz s i l * Mz s j k - Mz s j l * Mz s i k - 2 * (Mz s i j * Mz s k l)) =
      3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
           (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  have hsk : ∀ (s : Fin 7) (a b : Fin 8), Mz s b a = -Mz s a b := fun s a b => by
    have h := congrFun (congrFun (M_skew s) a) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M] at h
    exact_mod_cast h
  have split_sym : ∀ (p q r t : Fin 8),
      (∑ s : Fin 7, (Mz s p t * Mz s q r - Mz s q t * Mz s p r - 2 * (Mz s p q * Mz s r t))) =
      ∑ s : Fin 7, (Mz s r q * Mz s t p - Mz s t q * Mz s r p - 2 * (Mz s r t * Mz s p q)) := by
    intro p q r t
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsk s q r, hsk s p t, hsk s q t, hsk s p r]; ring
  have Mz_val : ∀ (a : Fin 7) (p q : Fin 8), Mz a p q =
      if hs : a.val < 3 then
        if hp : p.val < 4 then
          if hq : q.val < 4 then Lz ⟨a.val, hs⟩ ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
        else if hq : q.val < 4 then 0 else Lmz ⟨a.val, hs⟩ ⟨p.val - 4, by omega⟩ ⟨q.val - 4, by omega⟩
      else
        if hp : p.val < 4 then
          if hq : q.val < 4 then 0 else -Bz ⟨a.val - 3, by omega⟩ ⟨q.val - 4, by omega⟩ ⟨p.val, hp⟩
        else if hq : q.val < 4 then Bz ⟨a.val - 3, by omega⟩ ⟨p.val - 4, by omega⟩ ⟨q.val, hq⟩ else 0 :=
    fun _ _ _ => rfl
  have s_fin : ∀ (p q r t : Fin 8),
      (∑ s : Fin 7, (Mz s p t * Mz s q r - Mz s q t * Mz s p r - 2 * (Mz s p q * Mz s r t))) =
      (Mz 0 p t * Mz 0 q r - Mz 0 q t * Mz 0 p r - 2 * (Mz 0 p q * Mz 0 r t)) +
      (Mz 1 p t * Mz 1 q r - Mz 1 q t * Mz 1 p r - 2 * (Mz 1 p q * Mz 1 r t)) +
      (Mz 2 p t * Mz 2 q r - Mz 2 q t * Mz 2 p r - 2 * (Mz 2 p q * Mz 2 r t)) +
      (Mz 3 p t * Mz 3 q r - Mz 3 q t * Mz 3 p r - 2 * (Mz 3 p q * Mz 3 r t)) +
      (Mz 4 p t * Mz 4 q r - Mz 4 q t * Mz 4 p r - 2 * (Mz 4 p q * Mz 4 r t)) +
      (Mz 5 p t * Mz 5 q r - Mz 5 q t * Mz 5 p r - 2 * (Mz 5 p q * Mz 5 r t)) +
      (Mz 6 p t * Mz 6 q r - Mz 6 q t * Mz 6 p r - 2 * (Mz 6 p q * Mz 6 r t)) := by
    intros; rw [Fin.sum_univ_seven]
  rw [s_fin]
  have hlt : (0 : Fin 7).val < 3 ∧ (1 : Fin 7).val < 3 ∧ (2 : Fin 7).val < 3 ∧
      ¬(3 : Fin 7).val < 3 ∧ ¬(4 : Fin 7).val < 3 ∧ ¬(5 : Fin 7).val < 3 ∧ ¬(6 : Fin 7).val < 3 := by
    decide
  rcases hlt with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have h3v : (⟨(3 : Fin 7).val - 3, by omega⟩ : Fin 4) = 0 := rfl
  have h4v : (⟨(4 : Fin 7).val - 3, by omega⟩ : Fin 4) = 1 := rfl
  have h5v : (⟨(5 : Fin 7).val - 3, by omega⟩ : Fin 4) = 2 := rfl
  have h6v : (⟨(6 : Fin 7).val - 3, by omega⟩ : Fin 4) = 3 := rfl
  have h0v : (⟨(0 : Fin 7).val, h0⟩ : Fin 3) = 0 := rfl
  have h1v : (⟨(1 : Fin 7).val, h1⟩ : Fin 3) = 1 := rfl
  have h2v : (⟨(2 : Fin 7).val, h2⟩ : Fin 3) = 2 := rfl
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;>
    by_cases hk : k.val < 4 <;> by_cases hl : l.val < 4
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, h0v, h1v, h2v, h3v, h4v, h5v, h6v,
      hi, hj, hk, hl, ↓reduceDIte]
    have h := R_block_LL ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ ⟨l.val, hl⟩
    simp only [Fin.ext_iff] at h ⊢
    linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hl (e ▸ hi), show j ≠ l from fun e => hl (e ▸ hj), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show j ≠ k from fun e => hk (e ▸ hj), show i ≠ k from fun e => hk (e ▸ hi), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, h0v, h1v, h2v, h3v, h4v, h5v, h6v,
      hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hl (e ▸ hi), show j ≠ l from fun e => hl (e ▸ hj), ↓reduceIte]
    have h := R_block_ppmm ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val - 4, by omega⟩ ⟨l.val - 4, by omega⟩
    linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show j ≠ k from fun e => hj (e.symm ▸ hk), show j ≠ l from fun e => hj (e.symm ▸ hl), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hl (e ▸ hi), show j ≠ k from fun e => hj (e.symm ▸ hk), ↓reduceIte]
    have h := R_block_pmpm ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ ⟨k.val, hk⟩ ⟨l.val - 4, by omega⟩
    simp only [Fin.mk.injEq, Fin.ext_iff] at h ⊢
    by_cases hik : i.val = k.val <;> by_cases hjl : j.val = l.val
    · simp [hik, hjl] at h ⊢; linarith
    · have : j.val - 4 ≠ l.val - 4 := by omega
      simp [hik, hjl, this] at h ⊢; linarith
    · simp [hik, hjl] at h ⊢; linarith
    · simp [hik, hjl] at h ⊢; linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ k from fun e => hk (e ▸ hi), show j ≠ l from fun e => hj (e.symm ▸ hl), ↓reduceIte]
    have h := R_block_pmpm ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ ⟨l.val, hl⟩ ⟨k.val - 4, by omega⟩
    simp only [Fin.mk.injEq, Fin.ext_iff] at h ⊢
    by_cases hil : i.val = l.val <;> by_cases hjk : j.val = k.val
    · simp [hil, hjk] at h ⊢; linarith
    · have : j.val - 4 ≠ k.val - 4 := by omega
      simp [hil, hjk, this] at h ⊢; linarith
    · simp [hil, hjk] at h ⊢; linarith
    · simp [hil, hjk] at h ⊢; linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hl (e ▸ hi), show i ≠ k from fun e => hk (e ▸ hi), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hi (e.symm ▸ hl), show i ≠ k from fun e => hi (e.symm ▸ hk), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show j ≠ l from fun e => hl (e ▸ hj), show i ≠ k from fun e => hi (e.symm ▸ hk), ↓reduceIte]
    have h := R_block_pmpm ⟨j.val, hj⟩ ⟨i.val - 4, by omega⟩ ⟨k.val, hk⟩ ⟨l.val - 4, by omega⟩
    simp only [Fin.mk.injEq, Fin.ext_iff] at h ⊢
    by_cases hjk : j.val = k.val <;> by_cases hil : i.val = l.val
    · simp [hjk, hil] at h ⊢; linarith
    · have : i.val - 4 ≠ l.val - 4 := by omega
      simp [hjk, hil, this] at h ⊢; linarith
    · simp [hjk, hil] at h ⊢; linarith
    · simp [hjk, hil] at h ⊢; linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hi (e.symm ▸ hl), show j ≠ k from fun e => hk (e ▸ hj), ↓reduceIte]
    have h := R_block_pmpm ⟨j.val, hj⟩ ⟨i.val - 4, by omega⟩ ⟨l.val, hl⟩ ⟨k.val - 4, by omega⟩
    simp only [Fin.mk.injEq, Fin.ext_iff] at h ⊢
    by_cases hjl : j.val = l.val <;> by_cases hik : i.val = k.val
    · simp [hjl, hik] at h ⊢; linarith
    · have : i.val - 4 ≠ k.val - 4 := by omega
      simp [hjl, hik, this] at h ⊢; linarith
    · simp [hjl, hik] at h ⊢; linarith
    · simp [hjl, hik] at h ⊢; linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show j ≠ l from fun e => hl (e ▸ hj), show j ≠ k from fun e => hk (e ▸ hj), ↓reduceIte]; ring
  · rw [← s_fin, split_sym, s_fin]
    simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, h0v, h1v, h2v, h3v, h4v, h5v, h6v,
      hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hi (e.symm ▸ hl), show j ≠ l from fun e => hj (e.symm ▸ hl),
      show j ≠ k from fun e => hj (e.symm ▸ hk), show i ≠ k from fun e => hi (e.symm ▸ hk), ↓reduceIte]
    have h := R_block_ppmm ⟨k.val, hk⟩ ⟨l.val, hl⟩ ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
    linarith
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show j ≠ k from fun e => hj (e.symm ▸ hk), show i ≠ k from fun e => hi (e.symm ▸ hk), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, hi, hj, hk, hl, ↓reduceDIte,
      show i ≠ l from fun e => hi (e.symm ▸ hl), show j ≠ l from fun e => hj (e.symm ▸ hl), ↓reduceIte]; ring
  · simp only [Mz_val, h0, h1, h2, h3, h4, h5, h6, h0v, h1v, h2v, h3v, h4v, h5v, h6v,
      hi, hj, hk, hl, ↓reduceDIte]
    have h := R_block_Lm ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ ⟨k.val - 4, by omega⟩
      ⟨l.val - 4, by omega⟩
    have e1 : (i.val - 4 = l.val - 4) ↔ i.val = l.val := by omega
    have e2 : (j.val - 4 = k.val - 4) ↔ j.val = k.val := by omega
    have e3 : (j.val - 4 = l.val - 4) ↔ j.val = l.val := by omega
    have e4 : (i.val - 4 = k.val - 4) ↔ i.val = k.val := by omega
    simp only [Fin.ext_iff, e1, e2, e3, e4] at h ⊢
    linarith

private lemma R_sum_M (i j k l : Fin 8) :
    ∑ s : Fin 7, (M s i l * M s j k - M s j l * M s i k - 2 * (M s i j * M s k l)) =
      3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
           (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  have h := R_sum_M_int i j k l
  have hr : ((∑ s : Fin 7, (Mz s i l * Mz s j k - Mz s j l * Mz s i k -
      2 * (Mz s i j * Mz s k l)) : ℤ) : ℝ) =
      ((3 * ((if i = l then (1 : ℤ) else 0) * (if j = k then 1 else 0) -
             (if j = l then 1 else 0) * (if i = k then 1 else 0)) : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) h
  simpa only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, M] using hr

private lemma M_off_diag_span {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X)
    (h0 : X * M 0 = -(M 0 * X)) (h1 : X * M 1 = -(M 1 * X)) (h2 : X * M 2 = -(M 2 * X)) :
    X = ∑ a : Fin 4, X ⟨a.val + 4, by omega⟩ 0 • M ⟨a.val + 3, by omega⟩ := by
  have hP : X * (M 0 * M 1 * M 2) = -((M 0 * M 1 * M 2) * X) := by
    calc X * (M 0 * M 1 * M 2) = X * M 0 * M 1 * M 2 := by simp only [mul_assoc]
      _ = -(M 0 * X) * M 1 * M 2 := by rw [h0]
      _ = -(M 0 * (X * M 1) * M 2) := by simp only [neg_mul, mul_assoc]
      _ = M 0 * M 1 * (X * M 2) := by rw [h1]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((M 0 * M 1 * M 2) * X) := by rw [h2]; simp only [mul_neg, mul_assoc]
  have hblk : ∀ i j : Fin 8, (i.val < 4 ↔ j.val < 4) → X i j = 0 := by
    intro i j hij
    have e := congrFun (congrFun hP i) j
    have hdiag : ∀ (a b : Fin 8), (M 0 * M 1 * M 2) a b =
        if a = b then (if a.val < 4 then (1 : ℝ) else -1) else 0 := fun a b => by
      rw [M_012_entry]; by_cases h : a = b <;> by_cases ha : a.val < 4 <;> simp [h, ha]
    simp only [Matrix.mul_apply, Matrix.neg_apply, hdiag, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
    by_cases hi : i.val < 4
    · have hj : j.val < 4 := hij.mp hi
      simp [hi, hj] at e; linarith
    · have hj : ¬j.val < 4 := fun h => hi (hij.mpr h)
      simp [hi, hj] at e; linarith
  have hent : ∀ (s : Fin 3) (i j : Fin 8),
      (∑ k : Fin 8, X i k * M ⟨s.val, by omega⟩ k j) =
      -(∑ k : Fin 8, M ⟨s.val, by omega⟩ i k * X k j) := by
    intro s i j
    have hs : X * M ⟨s.val, by omega⟩ = -(M ⟨s.val, by omega⟩ * X) := by
      fin_cases s <;> assumption
    simpa only [Matrix.mul_apply, Matrix.neg_apply] using congrFun (congrFun hs i) j
  have hc1 : ∀ a : Fin 4, X ⟨a.val + 4, by omega⟩ 1 =
      -(∑ k : Fin 8, M 0 ⟨a.val + 4, by omega⟩ k * X k 0) := by
    intro a
    have h := hent 0 ⟨a.val + 4, by omega⟩ 0
    have hl : (∑ k : Fin 8, X ⟨a.val + 4, by omega⟩ k * M 0 k 0) = X ⟨a.val + 4, by omega⟩ 1 := by
      rw [Fin.sum_univ_eight]; simp [M, Mz, Lz]
    rw [show (⟨(0 : Fin 3).val, by omega⟩ : Fin 7) = 0 from rfl] at h
    linarith
  have hc2 : ∀ a : Fin 4, X ⟨a.val + 4, by omega⟩ 2 =
      -(∑ k : Fin 8, M 1 ⟨a.val + 4, by omega⟩ k * X k 0) := by
    intro a
    have h := hent 1 ⟨a.val + 4, by omega⟩ 0
    have hl : (∑ k : Fin 8, X ⟨a.val + 4, by omega⟩ k * M 1 k 0) = X ⟨a.val + 4, by omega⟩ 2 := by
      rw [Fin.sum_univ_eight]; simp [M, Mz, Lz]
    rw [show (⟨(1 : Fin 3).val, by omega⟩ : Fin 7) = 1 from rfl] at h
    linarith
  have hc3 : ∀ a : Fin 4, X ⟨a.val + 4, by omega⟩ 3 =
      -(∑ k : Fin 8, M 2 ⟨a.val + 4, by omega⟩ k * X k 0) := by
    intro a
    have h := hent 2 ⟨a.val + 4, by omega⟩ 0
    have hl : (∑ k : Fin 8, X ⟨a.val + 4, by omega⟩ k * M 2 k 0) = X ⟨a.val + 4, by omega⟩ 3 := by
      rw [Fin.sum_univ_eight]; simp [M, Mz, Lz]
    rw [show (⟨(2 : Fin 3).val, by omega⟩ : Fin 7) = 2 from rfl] at h
    linarith
  have hcol : ∀ (a j : Fin 4),
      X ⟨a.val + 4, by omega⟩ ⟨j.val, by omega⟩ =
      ∑ b : Fin 4, X ⟨b.val + 4, by omega⟩ 0 * (Bz b a j : ℝ) := by
    intro a j
    have h4 : (⟨(0 : Fin 4).val + 4, by omega⟩ : Fin 8) = 4 := rfl
    have h5 : (⟨(1 : Fin 4).val + 4, by omega⟩ : Fin 8) = 5 := rfl
    have h6 : (⟨(2 : Fin 4).val + 4, by omega⟩ : Fin 8) = 6 := rfl
    have h7 : (⟨(3 : Fin 4).val + 4, by omega⟩ : Fin 8) = 7 := rfl
    fin_cases j
    · rw [Fin.sum_univ_four]; simp [Bz, h4, h5, h6, h7]
      fin_cases a <;> simp [h4, h5, h6, h7]
    · have h := hc1 a; rw [Fin.sum_univ_eight] at h; rw [Fin.sum_univ_four]
      fin_cases a <;> simp [M, Mz, Lmz, Lz, Bz, h4, h5, h6, h7] at h ⊢ <;> linarith
    · have h := hc2 a; rw [Fin.sum_univ_eight] at h; rw [Fin.sum_univ_four]
      fin_cases a <;> simp [M, Mz, Lmz, Lz, Bz, h4, h5, h6, h7] at h ⊢ <;> linarith
    · have h := hc3 a; rw [Fin.sum_univ_eight] at h; rw [Fin.sum_univ_four]
      fin_cases a <;> simp [M, Mz, Lmz, Lz, Bz, h4, h5, h6, h7] at h ⊢ <;> linarith
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · rw [hblk i j (by simp [hi, hj])]
    rw [Fin.sum_univ_four]; simp [M, Mz, hi, hj]
  · rw [skew_entry' hX i j]
    have h := hcol ⟨j.val - 4, by omega⟩ ⟨i.val, hi⟩
    have hj_eq : (⟨j.val - 4 + 4, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
    rw [hj_eq] at h
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [M, Mz, hi, hj, Bz]
  · have h := hcol ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
    have hi_eq : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
    rw [hi_eq] at h
    rw [h]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [M, Mz, hi, hj, Bz]
  · rw [hblk i j (by simp [hi, hj])]
    rw [Fin.sum_univ_four]; simp [M, Mz, hi, hj]

private lemma M_lin_anticomm (u v : Fin 4 → ℝ) :
    (∑ a : Fin 4, u a • M ⟨a.val + 3, by omega⟩) *
      (∑ b : Fin 4, v b • M ⟨b.val + 3, by omega⟩) +
    (∑ b : Fin 4, v b • M ⟨b.val + 3, by omega⟩) *
      (∑ a : Fin 4, u a • M ⟨a.val + 3, by omega⟩) =
      (-(2 * (u ⬝ᵥ v))) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Finset.smul_sum, smul_smul]
  have hcomm_eq :
      (∑ x : Fin 4, ∑ y : Fin 4, (v x * u y) • (M ⟨y.val + 3, by omega⟩ * M ⟨x.val + 3, by omega⟩)) +
      (∑ x : Fin 4, ∑ y : Fin 4, (u x * v y) • (M ⟨y.val + 3, by omega⟩ * M ⟨x.val + 3, by omega⟩)) =
      ∑ a : Fin 4, (∑ b : Fin 4, (u a * v b) • (M ⟨a.val + 3, by omega⟩ * M ⟨b.val + 3, by omega⟩) +
        ∑ b : Fin 4, (v b * u a) • (M ⟨b.val + 3, by omega⟩ * M ⟨a.val + 3, by omega⟩)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [hcomm_eq]
  have h1 : ∀ a : Fin 4,
      (∑ b : Fin 4, (u a * v b) • (M ⟨a.val + 3, by omega⟩ * M ⟨b.val + 3, by omega⟩) +
        ∑ b : Fin 4, (v b * u a) • (M ⟨b.val + 3, by omega⟩ * M ⟨a.val + 3, by omega⟩)) =
      (-(2 * (u a * v a))) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    intro a
    rw [← Finset.sum_add_distrib]
    have ht : ∀ b : Fin 4,
        (u a * v b) • (M ⟨a.val + 3, by omega⟩ * M ⟨b.val + 3, by omega⟩) +
        (v b * u a) • (M ⟨b.val + 3, by omega⟩ * M ⟨a.val + 3, by omega⟩) =
        if a = b then (-(2 * (u a * v b))) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
      intro b
      rw [mul_comm (v b) (u a), ← smul_add, M_mul_rule]
      by_cases hab : a = b
      · subst hab; simp [smul_smul]; ring
      · have hne : (⟨a.val + 3, by omega⟩ : Fin 7) ≠ ⟨b.val + 3, by omega⟩ := by
          intro h; apply hab; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hab, hne]
    simp_rw [ht]
    simp
  have hsum : (∑ a : Fin 4, (∑ b : Fin 4,
        ((u a * v b) • (M ⟨a.val + 3, by omega⟩ * M ⟨b.val + 3, by omega⟩)) +
      ∑ b : Fin 4,
        ((v b * u a) • (M ⟨b.val + 3, by omega⟩ * M ⟨a.val + 3, by omega⟩)))) =
      ∑ a : Fin 4, (-(2 * (u a * v a))) • (1 : Matrix (Fin 8) (Fin 8) ℝ) :=
    Finset.sum_congr rfl fun a _ => h1 a
  rw [← Finset.sum_smul] at hsum
  convert hsum using 1
  congr 1
  simp only [dotProduct, Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma exists_unit_orth_fin4 {k : ℕ} (hk : k < 4) (v : Fin k → Fin 4 → ℝ) :
    ∃ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 ∧ ∀ i : Fin k, v i ⬝ᵥ x = 0 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i => v i ⬝ᵥ x
      map_add' := fun x y => by ext i; exact dotProduct_add (v i) x y
      map_smul' := fun r x => by ext i; simp [dotProduct_smul] }
  have hfin : Module.finrank ℝ (LinearMap.ker f) + k ≥ 4 := by
    have hle : Module.finrank ℝ (LinearMap.range f) ≤ k := by
      have := Submodule.finrank_le (LinearMap.range f)
      simpa [Module.finrank_pi, Fintype.card_fin] using this
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_pi, Fintype.card_fin] at hrank
    omega
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker f) := by omega
  have hnt : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨y, hy⟩, hne⟩ := exists_ne (0 : LinearMap.ker f)
  have hy0 : y ≠ 0 := fun h => hne (Subtype.ext h)
  have hpos_y : 0 < y ⬝ᵥ y := by
    have hnn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    exact lt_of_le_of_ne hnn (fun h => hy0 (dotProduct_self_eq_zero.mp h.symm))
  refine ⟨(Real.sqrt (y ⬝ᵥ y))⁻¹ • y, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos_y), inv_mul_cancel₀ (ne_of_gt hpos_y)]
  · intro i
    have hvy : v i ⬝ᵥ y = 0 := congrFun (LinearMap.mem_ker.mp hy) i
    rw [dotProduct_smul, smul_eq_mul, hvy, mul_zero]

private lemma extend_orthonormal_fin4 (k : ℕ) (v : Fin k → Fin 4 → ℝ)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    k ≤ 4 ∧ ∃ w : Fin 4 → Fin 4 → ℝ,
      (∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) ∧
      ∀ (i : Fin k) (hi : i.val < 4), w ⟨i.val, hi⟩ = v i := by
  have hle : k ≤ 4 := by
    have hli : LinearIndependent ℝ v := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
      have := congrArg (fun x => x ⬝ᵥ v i) hg
      simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hv] at this
      simpa using this
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi] using this
  refine ⟨hle, ?_⟩
  have hstep : ∀ d : ℕ, d ≤ 4 →
      ∀ (u : Fin (4 - d) → Fin 4 → ℝ),
        (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) →
        ∃ w : Fin 4 → Fin 4 → ℝ,
          (∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) ∧
          ∀ (i : Fin (4 - d)), w ⟨i.val, by omega⟩ = u i := by
    intro d
    induction d with
    | zero =>
      intro _ u hu
      exact ⟨u, hu, fun i => rfl⟩
    | succ d ih =>
      intro hd u hu
      obtain ⟨x, hx1, hx0⟩ := exists_unit_orth_fin4 (k := 4 - (d + 1)) (by omega) u
      let u' : Fin (4 - d) → Fin 4 → ℝ := fun i =>
        if hi : i.val < 4 - (d + 1) then u ⟨i.val, hi⟩ else x
      have hu' : ∀ i j, u' i ⬝ᵥ u' j = if i = j then 1 else 0 := by
        intro i j
        by_cases hi : i.val < 4 - (d + 1) <;> by_cases hj : j.val < 4 - (d + 1)
        · simp only [u', hi, hj, ↓reduceDIte, hu, Fin.ext_iff]
        · simp only [u', hi, hj, ↓reduceDIte, hx0,
            show i ≠ j from fun e => hj (e ▸ hi), ↓reduceIte]
        · simp only [u', hi, hj, ↓reduceDIte, dotProduct_comm x, hx0,
            show i ≠ j from fun e => hi (e.symm ▸ hj), ↓reduceIte]
        · have hij : i = j := Fin.ext (by omega)
          simp only [u', hi, hj, ↓reduceDIte, hij, ↓reduceIte, hx1]
      obtain ⟨w, hw1, hw2⟩ := ih (by omega) u' hu'
      refine ⟨w, hw1, fun i => ?_⟩
      have h := hw2 ⟨i.val, by omega⟩
      simpa only [u', i.isLt, ↓reduceDIte] using h
  obtain ⟨w, hw1, hw2⟩ := hstep (4 - k) (by omega) (fun i => v ⟨i.val, by omega⟩) (fun i j => by
    have := hv ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    simpa [Fin.ext_iff] using this)
  exact ⟨w, hw1, fun i hi => by
    have := hw2 ⟨i.val, by omega⟩
    simpa using this⟩

private lemma normalize_vec {y : Fin 8 → ℝ} (hy : y ≠ 0) :
    ∃ u : Fin 8 → ℝ, u ⬝ᵥ u = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • y := by
  have hpos : 0 < y ⬝ᵥ y := by
    have hnn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    exact lt_of_le_of_ne hnn (fun h => hy (dotProduct_self_eq_zero.mp h.symm))
  have hc : (Real.sqrt (y ⬝ᵥ y))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hpos))
  refine ⟨(Real.sqrt (y ⬝ᵥ y))⁻¹ • y, ?_, (Real.sqrt (y ⬝ᵥ y))⁻¹, hc, rfl⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma exists_eig_vec {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : P * P = 1)
    (h1 : P ≠ 1) (h2 : P ≠ -1) :
    ∃ ep em : Fin 8 → ℝ, ep ⬝ᵥ ep = 1 ∧ em ⬝ᵥ em = 1 ∧ P *ᵥ ep = ep ∧ P *ᵥ em = -em := by
  have h_pos : ∃ x : Fin 8 → ℝ, (P + 1) *ᵥ x ≠ 0 := by
    by_contra h
    push Not at h
    apply h2
    have : P + 1 = 0 := by
      ext i j; have := congrFun (h (Pi.single j 1)) i; simpa using this
    exact eq_neg_of_add_eq_zero_left this
  have h_neg : ∃ y : Fin 8 → ℝ, (P - 1) *ᵥ y ≠ 0 := by
    by_contra h
    push Not at h
    apply h1
    have : P - 1 = 0 := by
      ext i j; have := congrFun (h (Pi.single j 1)) i; simpa using this
    exact sub_eq_zero.mp this
  obtain ⟨x, hx⟩ := h_pos
  obtain ⟨y, hy⟩ := h_neg
  obtain ⟨ep, hep1, cp, _, hcp⟩ := normalize_vec hx
  obtain ⟨em, hem1, cm, _, hcm⟩ := normalize_vec hy
  refine ⟨ep, em, hep1, hem1, ?_, ?_⟩
  · rw [hcp, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_add, hP, mul_one, add_comm]
  · rw [hcm, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_sub, hP, mul_one,
      ← smul_neg, ← Matrix.neg_mulVec, neg_sub]

private lemma extend_to_seven {m : ℕ} (hm : 3 ≤ m) (J : Fin m → Matrix (Fin 8) (Fin 8) ℝ)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hq : m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r) :
    m ≤ 7 ∧ ∃ (U : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 4 → Fin 4 → ℝ)
      (J' : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      (∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) ∧
      (∀ s : Fin 3, J' ⟨s.val, by omega⟩ = M ⟨s.val, by omega⟩) ∧
      (∀ a : Fin 4, J' ⟨a.val + 3, by omega⟩ = ∑ b : Fin 4, w a b • M ⟨b.val + 3, by omega⟩) ∧
      (∀ (s : Fin m) (hs : s.val < 7), J' ⟨s.val, hs⟩ = U.transpose * J s * U) := by
  let J0 := J ⟨0, by omega⟩
  let J1 := J ⟨1, by omega⟩
  let J2 := J ⟨2, by omega⟩
  have h01 : J0 * J1 = -(J1 * J0) := hJ3 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have h02 : J0 * J2 = -(J2 * J0) := hJ3 ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h12 : J1 * J2 = -(J2 * J1) := hJ3 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h10 : J1 * J0 = -(J0 * J1) := hJ3 ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have h20 : J2 * J0 = -(J0 * J2) := hJ3 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have h21 : J2 * J1 = -(J1 * J2) := hJ3 ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have hs0 : J0.transpose = -J0 := hJ1 ⟨0, by omega⟩
  have hs1 : J1.transpose = -J1 := hJ1 ⟨1, by omega⟩
  have hs2 : J2.transpose = -J2 := hJ1 ⟨2, by omega⟩
  have hq0 : J0 * J0 = -1 := hJ2 ⟨0, by omega⟩
  have hq1 : J1 * J1 = -1 := hJ2 ⟨1, by omega⟩
  have hq2 : J2 * J2 = -1 := hJ2 ⟨2, by omega⟩
  let P := J0 * J1 * J2
  have hPt : P.transpose = P := by
    simp only [P, Matrix.transpose_mul, hs0, hs1, hs2, mul_neg, neg_mul, neg_neg]
    calc -(J2 * (J1 * J0)) = -(J2 * (-(J0 * J1))) := by rw [h10]
      _ = (J2 * J0) * J1 := by simp only [mul_neg, neg_neg, mul_assoc]
      _ = -((J0 * J2) * J1) := by rw [h20]; simp only [neg_mul]
      _ = -(J0 * (J2 * J1)) := by simp only [mul_assoc]
      _ = J0 * (J1 * J2) := by rw [h21]; simp only [mul_neg, neg_neg]
      _ = J0 * J1 * J2 := by simp only [mul_assoc]
  have hPsq : P * P = 1 := by
    calc P * P = J0 * J1 * (J2 * J0) * J1 * J2 := by simp only [P, mul_assoc]
      _ = -(J0 * (J1 * J0) * J2 * J1 * J2) := by rw [h20]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = J0 * J0 * J1 * (J2 * J1) * J2 := by rw [h10]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(J1 * (J2 * J1) * J2) := by rw [hq0]; simp only [neg_mul, one_mul, mul_assoc]
      _ = J1 * J1 * (J2 * J2) := by rw [h21]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = 1 := by rw [hq1, hq2]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
  have hP_ne : P ≠ 1 ∧ P ≠ -1 := by
    by_cases hm3 : m = 3
    · have hnq := hq hm3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      refine ⟨fun hp => hnq.2 ?_, fun hp => hnq.1 ?_⟩
      · have h := congrArg (· * J2) hp
        simp only [P, mul_assoc, hq2, mul_neg, mul_one, one_mul] at h
        exact neg_eq_iff_eq_neg.mp h
      · have h := congrArg (· * J2) hp
        simp only [P, mul_assoc, hq2, mul_neg, mul_one, neg_mul, one_mul, neg_inj] at h
        exact h
    · have hm4 : 3 < m := by omega
      let J3 := J ⟨3, hm4⟩
      have h30 : J3 * J0 = -(J0 * J3) := hJ3 ⟨3, hm4⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
      have h31 : J3 * J1 = -(J1 * J3) := hJ3 ⟨3, hm4⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      have h32 : J3 * J2 = -(J2 * J3) := hJ3 ⟨3, hm4⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
      have h3P : J3 * P = -(P * J3) := by
        calc J3 * P = (J3 * J0) * J1 * J2 := by simp only [P, mul_assoc]
          _ = -(J0 * (J3 * J1) * J2) := by rw [h30]; simp only [neg_mul, mul_assoc]
          _ = J0 * J1 * (J3 * J2) := by rw [h31]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = -(P * J3) := by rw [h32]; simp only [P, mul_neg, mul_assoc]
      have hJ3ne : J3 ≠ 0 := fun h => by
        have hsq := hJ2 ⟨3, hm4⟩
        change J3 * J3 = -1 at hsq
        rw [h, zero_mul] at hsq
        have e := congrFun (congrFun hsq 0) 0; simp at e
      refine ⟨fun hp => hJ3ne ?_, fun hp => hJ3ne ?_⟩
      · rw [hp, mul_one, one_mul] at h3P; ext i j
        have := congrFun (congrFun h3P i) j
        simp only [Matrix.neg_apply] at this
        simp only [Matrix.zero_apply]; linarith
      · rw [hp, mul_neg, mul_one, neg_mul, one_mul, neg_neg] at h3P; ext i j
        have := congrFun (congrFun h3P i) j
        simp only [Matrix.neg_apply] at this
        simp only [Matrix.zero_apply]; linarith
  obtain ⟨ep, em, hep1, hem1, hPep, hPem⟩ := exists_eig_vec hPsq hP_ne.1 hP_ne.2
  have hPcomm : ∀ (K : Matrix (Fin 8) (Fin 8) ℝ),
      (K = J0 ∨ K = J1 ∨ K = J2) → K * P = P * K := by
    intro K hK
    rcases hK with rfl | rfl | rfl
    · calc J0 * P = (J0 * J0) * J1 * J2 := by simp only [P, mul_assoc]
        _ = -(J1 * J2) := by rw [hq0]; simp only [neg_mul, one_mul]
        _ = J0 * J0 * (J1 * J2) := by rw [hq0]; simp only [neg_mul, one_mul]
        _ = J0 * (J0 * J1) * J2 := by simp only [mul_assoc]
        _ = -(J0 * (J1 * J0) * J2) := by rw [h01]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = P * J0 := by
            rw [mul_assoc J0 (J1 * J0) J2, mul_assoc J1 J0 J2, h02]
            simp only [P, mul_neg, neg_neg, mul_assoc]
    · calc J1 * P = (J1 * J0) * J1 * J2 := by simp only [P, mul_assoc]
        _ = -(J0 * (J1 * J1) * J2) := by rw [h10]; simp only [neg_mul, mul_assoc]
        _ = J0 * J2 := by rw [hq1]; simp only [mul_neg, mul_one, neg_mul, neg_neg]
        _ = -(J0 * (J1 * J1) * J2) := by rw [hq1]; simp only [mul_neg, mul_one, neg_mul, neg_neg]
        _ = -(J0 * J1 * (J1 * J2)) := by simp only [mul_assoc]
        _ = P * J1 := by rw [h12]; simp only [P, mul_neg, neg_neg, mul_assoc]
    · calc J2 * P = (J2 * J0) * J1 * J2 := by simp only [P, mul_assoc]
        _ = -(J0 * (J2 * J1) * J2) := by rw [h20]; simp only [neg_mul, mul_assoc]
        _ = P * J2 := by rw [h21]; simp only [P, mul_neg, neg_mul, neg_neg, mul_assoc]
  have hP_dot : ∀ u v : Fin 8 → ℝ, P *ᵥ u = u → P *ᵥ v = -v → u ⬝ᵥ v = 0 := by
    intro u v hu hv
    have h1 : (P *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (P *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt]
    rw [hu, hv, dotProduct_neg] at h1
    linarith
  have hJ_dot : ∀ {K : Matrix (Fin 8) (Fin 8) ℝ}, K.transpose = -K → K * K = -1 →
      ∀ u v : Fin 8 → ℝ, (K *ᵥ u) ⬝ᵥ (K *ᵥ v) = u ⬝ᵥ v := by
    intro K hKt hKq u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKt, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, hKq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg, dotProduct_comm]
  have he_01 : (J0 * J1) *ᵥ ep = -(J2 *ᵥ ep) := by
    have h' : J2 *ᵥ (P *ᵥ ep) = J2 *ᵥ ep := congrArg (J2 *ᵥ ·) hPep
    have hJP : J2 * P = -(J0 * J1) := by
      calc J2 * P = P * J2 := hPcomm J2 (Or.inr (Or.inr rfl))
        _ = J0 * J1 * (J2 * J2) := by simp only [P, mul_assoc]
        _ = -(J0 * J1) := by rw [hq2]; simp only [mul_neg, mul_one]
    rw [Matrix.mulVec_mulVec, hJP, Matrix.neg_mulVec] at h'
    exact neg_eq_iff_eq_neg.mp h'
  have he_02 : (J0 * J2) *ᵥ ep = J1 *ᵥ ep := by
    have h2 : J2 *ᵥ ep = -((J0 * J1) *ᵥ ep) := neg_eq_iff_eq_neg.mp he_01.symm
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← mul_assoc, hq0, neg_mul, one_mul, Matrix.neg_mulVec, neg_neg]
  have he_12 : (J1 * J2) *ᵥ ep = -(J0 *ᵥ ep) := by
    have h2 : J2 *ᵥ ep = -((J0 * J1) *ᵥ ep) := neg_eq_iff_eq_neg.mp he_01.symm
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← mul_assoc, h10, neg_mul, mul_assoc, hq1, mul_neg, mul_one, neg_neg]
  have hf_01 : (J0 * J1) *ᵥ em = J2 *ᵥ em := by
    have h' : J2 *ᵥ (P *ᵥ em) = J2 *ᵥ (-em) := congrArg (J2 *ᵥ ·) hPem
    have hJP : J2 * P = -(J0 * J1) := by
      calc J2 * P = P * J2 := hPcomm J2 (Or.inr (Or.inr rfl))
        _ = J0 * J1 * (J2 * J2) := by simp only [P, mul_assoc]
        _ = -(J0 * J1) := by rw [hq2]; simp only [mul_neg, mul_one]
    rw [Matrix.mulVec_mulVec, hJP, Matrix.neg_mulVec, Matrix.mulVec_neg] at h'
    exact neg_injective h'
  have hf_02 : (J0 * J2) *ᵥ em = -(J1 *ᵥ em) := by
    rw [← Matrix.mulVec_mulVec, ← hf_01, Matrix.mulVec_mulVec, ← mul_assoc, hq0,
      neg_mul, one_mul, Matrix.neg_mulVec]
  have hf_12 : (J1 * J2) *ᵥ em = J0 *ᵥ em := by
    rw [← Matrix.mulVec_mulVec, ← hf_01, Matrix.mulVec_mulVec,
      ← mul_assoc, h10, neg_mul, mul_assoc, hq1, mul_neg, mul_one, neg_neg]
  let cols : Fin 8 → Fin 8 → ℝ :=
    ![ep, J0 *ᵥ ep, J1 *ᵥ ep, J2 *ᵥ ep, em, J0 *ᵥ em, J1 *ᵥ em, -(J2 *ᵥ em)]
  have hcols_orth : ∀ a b : Fin 8, cols a ⬝ᵥ cols b = if a = b then 1 else 0 := by
    have hpe : ∀ K, (K = J0 ∨ K = J1 ∨ K = J2) → P *ᵥ (K *ᵥ ep) = K *ᵥ ep := fun K hK => by
      rw [Matrix.mulVec_mulVec, ← hPcomm K hK, ← Matrix.mulVec_mulVec, hPep]
    have hme : ∀ K, (K = J0 ∨ K = J1 ∨ K = J2) → P *ᵥ (K *ᵥ em) = -(K *ᵥ em) := fun K hK => by
      rw [Matrix.mulVec_mulVec, ← hPcomm K hK, ← Matrix.mulVec_mulVec, hPem, Matrix.mulVec_neg]
    have hskew_pair : ∀ (A B C : Matrix (Fin 8) (Fin 8) ℝ) (u : Fin 8 → ℝ),
        A.transpose = -A → C.transpose = -C →
        (A * B) *ᵥ u = C *ᵥ u ∨ (A * B) *ᵥ u = -(C *ᵥ u) →
        (A *ᵥ u) ⬝ᵥ (B *ᵥ u) = 0 := by
      intro A B C u hAt hCt hAB
      rw [dotProduct_comm, skew_dot hAt, Matrix.mulVec_mulVec]
      rcases hAB with h | h
      · rw [h, skew_self_dot hCt, neg_zero]
      · rw [h, dotProduct_neg, skew_self_dot hCt, neg_zero, neg_zero]
    intro a b
    have hd_pp : ∀ (i j : Fin 4), cols ⟨i.val, by omega⟩ ⬝ᵥ cols ⟨j.val, by omega⟩ =
        if i = j then 1 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [cols, hep1, hJ_dot hs0 hq0, hJ_dot hs1 hq1, hJ_dot hs2 hq2,
          skew_self_dot hs0, skew_self_dot hs1, skew_self_dot hs2,
          dotProduct_comm _ ep,
          hskew_pair J0 J1 J2 ep hs0 hs2 (Or.inr he_01),
          hskew_pair J1 J0 J2 ep hs1 hs2 (Or.inl (by rw [h10, Matrix.neg_mulVec, he_01, neg_neg])),
          hskew_pair J0 J2 J1 ep hs0 hs1 (Or.inl he_02),
          hskew_pair J2 J0 J1 ep hs2 hs1 (Or.inr (by rw [h20, Matrix.neg_mulVec, he_02])),
          hskew_pair J1 J2 J0 ep hs1 hs0 (Or.inr he_12),
          hskew_pair J2 J1 J0 ep hs2 hs0 (Or.inl (by rw [h21, Matrix.neg_mulVec, he_12, neg_neg]))]
    have hd_mm : ∀ (i j : Fin 4), cols ⟨i.val + 4, by omega⟩ ⬝ᵥ cols ⟨j.val + 4, by omega⟩ =
        if i = j then 1 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [cols, hem1, hJ_dot hs0 hq0, hJ_dot hs1 hq1, hJ_dot hs2 hq2,
          skew_self_dot hs0, skew_self_dot hs1, skew_self_dot hs2,
          dotProduct_comm _ em,
          hskew_pair J0 J1 J2 em hs0 hs2 (Or.inl hf_01),
          hskew_pair J1 J0 J2 em hs1 hs2 (Or.inr (by rw [h10, Matrix.neg_mulVec, hf_01])),
          hskew_pair J0 J2 J1 em hs0 hs1 (Or.inr hf_02),
          hskew_pair J2 J0 J1 em hs2 hs1 (Or.inl (by rw [h20, Matrix.neg_mulVec, hf_02, neg_neg])),
          hskew_pair J1 J2 J0 em hs1 hs0 (Or.inl hf_12),
          hskew_pair J2 J1 J0 em hs2 hs0 (Or.inr (by rw [h21, Matrix.neg_mulVec, hf_12]))]
    have hp_col : ∀ i : Fin 4, P *ᵥ cols ⟨i.val, by omega⟩ = cols ⟨i.val, by omega⟩ := by
      intro i; fin_cases i
      · exact hPep
      · exact hpe J0 (Or.inl rfl)
      · exact hpe J1 (Or.inr (Or.inl rfl))
      · exact hpe J2 (Or.inr (Or.inr rfl))
    have hm_col : ∀ i : Fin 4, P *ᵥ cols ⟨i.val + 4, by omega⟩ = -cols ⟨i.val + 4, by omega⟩ := by
      intro i; fin_cases i
      · exact hPem
      · exact hme J0 (Or.inl rfl)
      · exact hme J1 (Or.inr (Or.inl rfl))
      · show P *ᵥ (-(J2 *ᵥ em)) = -(-(J2 *ᵥ em))
        rw [Matrix.mulVec_neg, hme J2 (Or.inr (Or.inr rfl))]
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · simpa [Fin.ext_iff] using hd_pp ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · have := hP_dot (cols a) (cols b) (hp_col ⟨a.val, ha⟩)
        (by simpa [Nat.sub_add_cancel (by omega : 4 ≤ b.val)] using hm_col ⟨b.val - 4, by omega⟩)
      simpa [show a ≠ b from fun e => hb (e ▸ ha)] using this
    · have := hP_dot (cols b) (cols a) (hp_col ⟨b.val, hb⟩)
        (by simpa [Nat.sub_add_cancel (by omega : 4 ≤ a.val)] using hm_col ⟨a.val - 4, by omega⟩)
      rw [dotProduct_comm] at this
      simpa [show a ≠ b from fun e => ha (e.symm ▸ hb)] using this
    · have ha' : (⟨a.val - 4 + 4, by omega⟩ : Fin 8) = a := Fin.ext (by dsimp; omega)
      have hb' : (⟨b.val - 4 + 4, by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
      have h := hd_mm ⟨a.val - 4, by omega⟩ ⟨b.val - 4, by omega⟩
      have hab : (a.val - 4 = b.val - 4) ↔ a = b :=
        ⟨fun e => Fin.ext (by omega), fun e => by subst e; rfl⟩
      simpa only [ha', hb', Fin.mk.injEq, hab] using h
  let U : Matrix (Fin 8) (Fin 8) ℝ := fun i j => cols j i
  have hUtU : U.transpose * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.one_apply]
    exact hcols_orth a b
  have hUUt : U * U.transpose = 1 := mul_eq_one_comm.mp hUtU
  have hU_entry : ∀ (X : Matrix (Fin 8) (Fin 8) ℝ) (a b : Fin 8),
      (U.transpose * X * U) a b = cols a ⬝ᵥ X *ᵥ cols b := by
    intro X a b
    calc (U.transpose * X * U) a b
        = ∑ j : Fin 8, (∑ i : Fin 8, cols a i * X i j) * cols b j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rfl
      _ = ∑ j : Fin 8, ∑ i : Fin 8, cols a i * (X i j * cols b j) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i : Fin 8, ∑ j : Fin 8, cols a i * (X i j * cols b j) := Finset.sum_comm
      _ = cols a ⬝ᵥ X *ᵥ cols b := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hact_p : ∀ (s : Fin 3) (b : Fin 4),
      J ⟨s.val, by omega⟩ *ᵥ cols ⟨b.val, by omega⟩ =
      ∑ a : Fin 4, (Lz s a b : ℝ) • cols ⟨a.val, by omega⟩ := by
    have p00 : J0 *ᵥ (J0 *ᵥ ep) = -ep := by rw [Matrix.mulVec_mulVec, hq0, Matrix.neg_mulVec, Matrix.one_mulVec]
    have p11 : J1 *ᵥ (J1 *ᵥ ep) = -ep := by rw [Matrix.mulVec_mulVec, hq1, Matrix.neg_mulVec, Matrix.one_mulVec]
    have p22 : J2 *ᵥ (J2 *ᵥ ep) = -ep := by rw [Matrix.mulVec_mulVec, hq2, Matrix.neg_mulVec, Matrix.one_mulVec]
    have p01 : J0 *ᵥ (J1 *ᵥ ep) = -(J2 *ᵥ ep) := by rw [Matrix.mulVec_mulVec, he_01]
    have p02 : J0 *ᵥ (J2 *ᵥ ep) = J1 *ᵥ ep := by rw [Matrix.mulVec_mulVec, he_02]
    have p10 : J1 *ᵥ (J0 *ᵥ ep) = J2 *ᵥ ep := by rw [Matrix.mulVec_mulVec, h10, Matrix.neg_mulVec, he_01, neg_neg]
    have p12 : J1 *ᵥ (J2 *ᵥ ep) = -(J0 *ᵥ ep) := by rw [Matrix.mulVec_mulVec, he_12]
    have p20 : J2 *ᵥ (J0 *ᵥ ep) = -(J1 *ᵥ ep) := by rw [Matrix.mulVec_mulVec, h20, Matrix.neg_mulVec, he_02]
    have p21 : J2 *ᵥ (J1 *ᵥ ep) = J0 *ᵥ ep := by rw [Matrix.mulVec_mulVec, h21, Matrix.neg_mulVec, he_12, neg_neg]
    have hJ0_eq : J ⟨0, by omega⟩ = J0 := rfl
    have hJ1_eq : J ⟨1, by omega⟩ = J1 := rfl
    have hJ2_eq : J ⟨2, by omega⟩ = J2 := rfl
    have hc0 : cols 0 = ep := rfl
    have hc1 : cols 1 = J0 *ᵥ ep := rfl
    have hc2 : cols 2 = J1 *ᵥ ep := rfl
    have hc3 : cols 3 = J2 *ᵥ ep := rfl
    intro s b
    fin_cases s <;> fin_cases b <;>
      (rw [Fin.sum_univ_four]; dsimp only;
       simp only [Lz, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_smul, one_smul, neg_smul,
         zero_add, add_zero, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
         hc0, hc1, hc2, hc3, hJ0_eq, hJ1_eq, hJ2_eq,
         p00, p01, p02, p10, p11, p12, p20, p21, p22, neg_neg])
  have hact_m : ∀ (s : Fin 3) (b : Fin 4),
      J ⟨s.val, by omega⟩ *ᵥ cols ⟨b.val + 4, by omega⟩ =
      ∑ a : Fin 4, (Lmz s a b : ℝ) • cols ⟨a.val + 4, by omega⟩ := by
    have m00 : J0 *ᵥ (J0 *ᵥ em) = -em := by rw [Matrix.mulVec_mulVec, hq0, Matrix.neg_mulVec, Matrix.one_mulVec]
    have m11 : J1 *ᵥ (J1 *ᵥ em) = -em := by rw [Matrix.mulVec_mulVec, hq1, Matrix.neg_mulVec, Matrix.one_mulVec]
    have m22 : J2 *ᵥ (J2 *ᵥ em) = -em := by rw [Matrix.mulVec_mulVec, hq2, Matrix.neg_mulVec, Matrix.one_mulVec]
    have m01 : J0 *ᵥ (J1 *ᵥ em) = J2 *ᵥ em := by rw [Matrix.mulVec_mulVec, hf_01]
    have m02 : J0 *ᵥ (J2 *ᵥ em) = -(J1 *ᵥ em) := by rw [Matrix.mulVec_mulVec, hf_02]
    have m10 : J1 *ᵥ (J0 *ᵥ em) = -(J2 *ᵥ em) := by rw [Matrix.mulVec_mulVec, h10, Matrix.neg_mulVec, hf_01]
    have m12 : J1 *ᵥ (J2 *ᵥ em) = J0 *ᵥ em := by rw [Matrix.mulVec_mulVec, hf_12]
    have m20 : J2 *ᵥ (J0 *ᵥ em) = J1 *ᵥ em := by rw [Matrix.mulVec_mulVec, h20, Matrix.neg_mulVec, hf_02, neg_neg]
    have m21 : J2 *ᵥ (J1 *ᵥ em) = -(J0 *ᵥ em) := by rw [Matrix.mulVec_mulVec, h21, Matrix.neg_mulVec, hf_12]
    have hJ0_eq : J ⟨0, by omega⟩ = J0 := rfl
    have hJ1_eq : J ⟨1, by omega⟩ = J1 := rfl
    have hJ2_eq : J ⟨2, by omega⟩ = J2 := rfl
    have hc4 : cols 4 = em := rfl
    have hc5 : cols 5 = J0 *ᵥ em := rfl
    have hc6 : cols 6 = J1 *ᵥ em := rfl
    have hc7 : cols 7 = -(J2 *ᵥ em) := rfl
    intro s b
    fin_cases s <;> fin_cases b <;>
      (rw [Fin.sum_univ_four]; dsimp only;
       simp only [Lmz, Lz, ↓reduceIte, Fin.reduceEq, Int.cast_zero, Int.cast_one, Int.cast_neg,
         zero_smul, one_smul, neg_smul, neg_zero, zero_add, add_zero, Fin.isValue, Fin.zero_eta,
         Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
         show (3 : Fin 4).val = 3 from rfl, Nat.reduceAdd,
         hc4, hc5, hc6, hc7, hJ0_eq, hJ1_eq, hJ2_eq, Matrix.mulVec_neg,
         m00, m01, m02, m10, m11, m12, m20, m21, m22, neg_neg])
  have hJ012 : ∀ s : Fin 3, U.transpose * J ⟨s.val, by omega⟩ * U = M ⟨s.val, by omega⟩ := by
    intro s
    ext a b
    rw [hU_entry]
    by_cases hb : b.val < 4
    · have := hact_p s ⟨b.val, hb⟩
      have hb' : (⟨b.val, by omega⟩ : Fin 8) = b := rfl
      rw [hb'] at this
      rw [this, dotProduct_sum]
      simp_rw [dotProduct_smul, smul_eq_mul, hcols_orth]
      by_cases ha : a.val < 4
      · have hsum : (∑ x : Fin 4, (Lz s x ⟨b.val, hb⟩ : ℝ) *
            (if a = ⟨x.val, by omega⟩ then 1 else 0)) =
            (Lz s ⟨a.val, ha⟩ ⟨b.val, hb⟩ : ℝ) := by
          have : ∀ x : Fin 4, (a = ⟨x.val, by omega⟩) ↔ x = ⟨a.val, ha⟩ :=
            fun x => ⟨fun e => Fin.ext (congrArg Fin.val e).symm,
              fun e => Fin.ext (congrArg Fin.val e).symm⟩
          simp_rw [this]; simp
        rw [hsum]; simp [M, Mz, ha, hb, s.isLt]
      · simp [M, Mz, ha, hb, s.isLt]
        exact Finset.sum_eq_zero fun x _ => by
          simp [show a ≠ ⟨x.val, by omega⟩ from fun e => ha (by rw [e]; exact x.isLt)]
    · have := hact_m s ⟨b.val - 4, by omega⟩
      have hb' : (⟨b.val - 4 + 4, by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
      rw [hb'] at this
      rw [this, dotProduct_sum]
      simp_rw [dotProduct_smul, smul_eq_mul, hcols_orth]
      by_cases ha : a.val < 4
      · simp [M, Mz, ha, hb, s.isLt]
        exact Finset.sum_eq_zero fun x _ => by
          simp [show a ≠ ⟨x.val + 4, by omega⟩ from fun e => by
            have := congrArg Fin.val e; dsimp at this; omega]
      · have hsum : (∑ x : Fin 4, (Lmz s x ⟨b.val - 4, by omega⟩ : ℝ) *
            (if a = ⟨x.val + 4, by omega⟩ then 1 else 0)) =
            (Lmz s ⟨a.val - 4, by omega⟩ ⟨b.val - 4, by omega⟩ : ℝ) := by
          have : ∀ x : Fin 4, (a = ⟨x.val + 4, by omega⟩) ↔ x = ⟨a.val - 4, by omega⟩ :=
            fun x => ⟨fun e => by apply Fin.ext; have h := congrArg Fin.val e; change a.val = x.val + 4 at h; change x.val = a.val - 4; omega,
              fun e => by apply Fin.ext; have h := congrArg Fin.val e; change x.val = a.val - 4 at h; change a.val = x.val + 4; omega⟩
          simp_rw [this]
          simp
        rw [hsum]; simp [M, Mz, ha, hb, s.isLt]
  -- Expand all remaining J s (3 ≤ s < m) in span{M 3, M 4, M 5, M 6}
  let v : Fin (m - 3) → Fin 4 → ℝ := fun i a =>
    (U.transpose * J ⟨i.val + 3, by omega⟩ * U) ⟨a.val + 4, by omega⟩ 0
  have hX_span : ∀ i : Fin (m - 3),
      U.transpose * J ⟨i.val + 3, by omega⟩ * U =
        ∑ a : Fin 4, v i a • M ⟨a.val + 3, by omega⟩ := by
    intro i
    have hX_anti : ∀ s : Fin 3,
        (U.transpose * J ⟨i.val + 3, by omega⟩ * U) * M ⟨s.val, by omega⟩ =
        -(M ⟨s.val, by omega⟩ * (U.transpose * J ⟨i.val + 3, by omega⟩ * U)) := by
      intro s
      rw [← hJ012 s]
      have hmid : ∀ A B : Matrix (Fin 8) (Fin 8) ℝ,
          (U.transpose * A * U) * (U.transpose * B * U) = U.transpose * (A * B) * U := by
        intro A B
        calc (U.transpose * A * U) * (U.transpose * B * U)
            = U.transpose * A * (U * U.transpose) * B * U := by simp only [mul_assoc]
          _ = U.transpose * (A * B) * U := by rw [hUUt, mul_one]; simp only [mul_assoc]
      rw [hmid, hmid, hJ3 ⟨i.val + 3, by omega⟩ ⟨s.val, by omega⟩ (by
        intro e; have := congrArg Fin.val e; dsimp at this; omega)]
      simp only [mul_neg, neg_mul]
    exact M_off_diag_span
      (by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ1, mul_neg, neg_mul, mul_assoc])
      (hX_anti 0) (hX_anti 1) (hX_anti 2)
  have hv_orth : ∀ i j : Fin (m - 3), v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have hmul := M_lin_anticomm (v i) (v j)
    rw [← hX_span i, ← hX_span j] at hmul
    have hmid : ∀ A B : Matrix (Fin 8) (Fin 8) ℝ,
        (U.transpose * A * U) * (U.transpose * B * U) = U.transpose * (A * B) * U := by
      intro A B
      calc (U.transpose * A * U) * (U.transpose * B * U)
          = U.transpose * A * (U * U.transpose) * B * U := by simp only [mul_assoc]
        _ = U.transpose * (A * B) * U := by rw [hUUt, mul_one]; simp only [mul_assoc]
    rw [hmid, hmid, ← add_mul, ← mul_add] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    by_cases hij : i = j
    · subst hij
      rw [hJ2] at h00
      simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, hUtU,
        Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        smul_eq_mul] at h00
      simp only [↓reduceIte]
      linarith
    · have hne : (⟨i.val + 3, by omega⟩ : Fin m) ≠ ⟨j.val + 3, by omega⟩ := by
        intro e; apply hij; exact Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)
      rw [hJ3 _ _ hne, neg_add_cancel, mul_zero, zero_mul] at h00
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00
      simp only [hij, ↓reduceIte]
      linarith
  obtain ⟨hle, w, hw_orth, hw_ext⟩ := extend_orthonormal_fin4 (m - 3) v hv_orth
  let J' : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ := fun s =>
    if hs : s.val < 3 then M ⟨s.val, by omega⟩
    else ∑ b : Fin 4, w ⟨s.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩
  refine ⟨by omega, U, w, J', hUtU, hUUt, hw_orth, ?_, ?_, ?_⟩
  · intro s; simp [J', s.isLt]
  · intro a
    simp only [J', show ¬(a.val + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  · intro s hs
    by_cases h3 : s.val < 3
    · simp only [J', h3, ↓reduceDIte]
      exact (hJ012 ⟨s.val, h3⟩).symm
    · simp only [J', h3, ↓reduceDIte]
      have hw := hw_ext ⟨s.val - 3, by omega⟩ (by omega)
      rw [hw]
      have hs_eq : (⟨s.val - 3 + 3, by omega⟩ : Fin m) = s := Fin.ext (by dsimp; omega)
      have := hX_span ⟨s.val - 3, by omega⟩
      simpa only [hs_eq] using this.symm

private lemma trace_prod2_zero {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ2 : ∀ s, J s * J s = -1) (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    {s t : Fin 7} (hst : s ≠ t) : Matrix.trace (J s * J t) = 0 :=
  trace_eq_zero_of_anticomm (hJ2 s) (by
    rw [← mul_assoc (J s) (J s), hJ2 s, neg_mul, one_mul, mul_assoc (J s) (J t),
      hJ3 t s hst.symm, mul_neg, ← mul_assoc (J s) (J s), hJ2 s, neg_mul, one_mul,
      neg_neg])

private lemma trace_prod3_zero {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r s t : Fin 7) (hst : s ≠ t) : Matrix.trace (J r * (J s * J t)) = 0 := by
  by_cases hrs : r = s
  · subst hrs; rw [← mul_assoc, hJ2, neg_mul, one_mul, Matrix.trace_neg,
      trace_skew_zero (hJ1 t), neg_zero]
  · by_cases hrt : r = t
    · subst hrt
      rw [← mul_assoc, hJ3 r s hrs, neg_mul, mul_assoc, hJ2, mul_neg, mul_one, neg_neg]
      exact trace_skew_zero (hJ1 s)
    · have hex : ∃ u : Fin 7, u ≠ r ∧ u ≠ s ∧ u ≠ t := by
        have hlt : ({r, s, t} : Finset (Fin 7)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
        have hcard : ({r, s, t} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card := by
          simp; omega
        obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        refine ⟨u, ?_, ?_, ?_⟩ <;> intro h <;> apply hu <;> simp [h]
      obtain ⟨u, hur, hus, hut⟩ := hex
      exact trace_eq_zero_of_anticomm (hJ2 u) (by
        calc J u * (J r * (J s * J t))
            = (J u * J r) * J s * J t := by simp only [mul_assoc]
          _ = -(J r * (J u * J s) * J t) := by rw [hJ3 u r hur]; simp [neg_mul, mul_assoc]
          _ = J r * J s * (J u * J t) := by rw [hJ3 u s hus]; simp [mul_neg, neg_mul, mul_assoc]
          _ = -(J r * (J s * J t) * J u) := by rw [hJ3 u t hut]; simp [mul_neg, mul_assoc])

private lemma trace_prod4_zero {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    {s t u v : Fin 7} (hst : s < t) (huv : u < v) (hne : (s, t) ≠ (u, v)) :
    Matrix.trace ((J s * J t).transpose * (J u * J v)) = 0 := by
  have hst' : s ≠ t := ne_of_lt hst
  have huv' : u ≠ v := ne_of_lt huv
  have ht_eq : (J s * J t).transpose * (J u * J v) = J t * (J s * J u) * J v := by
    simp only [Matrix.transpose_mul, hJ1, neg_mul_neg, mul_assoc]
  rw [ht_eq]
  by_cases hsu : s = u
  · subst hsu
    have htv : t ≠ v := fun e => hne (by rw [e])
    rw [hJ2, mul_neg, mul_one, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 htv, neg_zero]
  · by_cases hsv : s = v
    · subst hsv
      have htu : t ≠ u := fun e => by subst e; exact absurd (lt_trans hst huv) (lt_irrefl _)
      have heq : J t * (J s * J u) * J s = J t * J u := by
        calc J t * (J s * J u) * J s
            = J t * (-(J u * J s)) * J s := by rw [hJ3 s u hsu]
          _ = -(J t * J u * (J s * J s)) := by simp [mul_neg, neg_mul, mul_assoc]
          _ = J t * J u := by rw [hJ2]; simp [mul_neg]
      rw [heq]; exact trace_prod2_zero hJ2 hJ3 htu
    · by_cases htu : t = u
      · subst htu
        have ht_comm : J t * (J s * J t) * J v = J s * J v := by
          calc J t * (J s * J t) * J v
              = (J t * J s) * J t * J v := by simp only [mul_assoc]
            _ = -(J s * (J t * J t)) * J v := by rw [hJ3 t s hst'.symm]; simp [neg_mul, mul_assoc]
            _ = J s * J v := by rw [hJ2]; simp [mul_neg, neg_mul]
        rw [ht_comm]; exact trace_prod2_zero hJ2 hJ3 hsv
      · by_cases htv : t = v
        · subst htv
          rw [Matrix.trace_mul_comm (J t * (J s * J u)) (J t), ← mul_assoc (J t) (J t),
            hJ2, neg_mul, one_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 hsu, neg_zero]
        · exact trace_eq_zero_of_anticomm (hJ2 s) (by
            have hlhs : J s * (J t * (J s * J u) * J v) = J t * J u * J v := by
              calc J s * (J t * (J s * J u) * J v)
                  = (J s * J t) * J s * J u * J v := by simp only [mul_assoc]
                _ = -(J t * (J s * J s) * J u * J v) := by
                    rw [hJ3 s t hst']; simp [neg_mul, mul_assoc]
                _ = J t * J u * J v := by rw [hJ2]; simp [mul_neg, neg_mul, mul_assoc]
            have hrhs : J t * (J s * J u) * J v * J s = -(J t * J u * J v) := by
              calc J t * (J s * J u) * J v * J s
                  = J t * J s * J u * (J v * J s) := by simp only [mul_assoc]
                _ = -(J t * J s * (J u * J s) * J v) := by
                    rw [hJ3 v s (Ne.symm hsv)]; simp [mul_neg, neg_mul, mul_assoc]
                _ = J t * (J s * J s) * J u * J v := by
                    rw [hJ3 u s (Ne.symm hsu)]; simp [mul_neg, neg_mul, mul_assoc]
                _ = -(J t * J u * J v) := by rw [hJ2]; simp [mul_neg, neg_mul, mul_assoc]
            rw [hlhs, hrhs, neg_neg])


private abbrev Pairs7 := { p : Fin 7 × Fin 7 // p.1 < p.2 }
private abbrev BasisIdx := Fin 7 ⊕ Pairs7
private abbrev Pairs8 := { p : Fin 8 × Fin 8 // p.1 < p.2 }

private lemma card_BasisIdx : Fintype.card BasisIdx = 28 := by decide
private lemma card_Pairs8 : Fintype.card Pairs8 = 28 := by decide

private def skewSub : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℝ) where
  carrier := { X | X.transpose = -X }
  add_mem' := fun {a b} ha hb => by
    show (a + b).transpose = -(a + b)
    rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' := fun r {a} ha => by
    show (r • a).transpose = -(r • a)
    rw [Matrix.transpose_smul, ha, smul_neg]

private lemma finrank_skewSub : Module.finrank ℝ skewSub = 28 := by
  let e : skewSub ≃ₗ[ℝ] (Pairs8 → ℝ) :=
    { toFun := fun X p => X.val p.val.1 p.val.2
      invFun := fun f =>
        ⟨fun i j => if h1 : i < j then f ⟨(i, j), h1⟩
          else if h2 : j < i then -f ⟨(j, i), h2⟩ else 0, by
          ext i j
          show (if h1 : j < i then f ⟨(j, i), h1⟩ else if h2 : i < j then -f ⟨(i, j), h2⟩ else 0) =
            -(if h1 : i < j then f ⟨(i, j), h1⟩ else if h2 : j < i then -f ⟨(j, i), h2⟩ else 0)
          by_cases h1 : i < j
          · simp only [h1, not_lt_of_gt h1, ↓reduceDIte]
          · by_cases h2 : j < i
            · simp only [h1, h2, ↓reduceDIte, neg_neg]
            · simp only [h1, h2, ↓reduceDIte, neg_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨X, hX⟩ => Subtype.ext <| by
        ext i j
        by_cases h1 : i < j
        · simp [h1]
        · by_cases h2 : j < i
          · simp only [h1, h2, ↓reduceDIte]
            exact (skew_entry hX j i).symm
          · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst hij
            simp only [h1, h2, ↓reduceDIte]
            have := skew_entry hX i i; linarith
      right_inv := fun f => by
        ext ⟨⟨i, j⟩, hij⟩; simp [hij] }
  rw [e.finrank_eq, Module.finrank_pi, card_Pairs8]

private lemma skew_expand_28 {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) :
    X = (∑ t : Fin 7, (Matrix.trace (X.transpose * J t) / 8) • J t) +
        (∑ p : Pairs7, (Matrix.trace (X.transpose * (J p.val.1 * J p.val.2)) / 8) •
          (J p.val.1 * J p.val.2)) := by
  let Bmat : BasisIdx → Matrix (Fin 8) (Fin 8) ℝ := fun a =>
    match a with
    | Sum.inl t => J t
    | Sum.inr p => J p.val.1 * J p.val.2
  have hBmem : ∀ a : BasisIdx, Bmat a ∈ skewSub := by
    intro a
    cases a with
    | inl t => exact hJ1 t
    | inr p =>
      show (J p.val.1 * J p.val.2).transpose = -(J p.val.1 * J p.val.2)
      rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 p.val.2 p.val.1 (ne_of_gt p.property)]
  have hBorth : ∀ a b : BasisIdx,
      Matrix.trace ((Bmat a).transpose * Bmat b) = if a = b then 8 else 0 := by
    intro a b
    cases a with
    | inl s =>
      cases b with
      | inl t =>
        by_cases hst : s = t
        · subst hst; simp [Bmat, trace_mul_skew_self (hJ1 s) (hJ2 s)]
        · simp only [Bmat, reduceCtorEq, hst, Sum.inl.injEq, ↓reduceIte, hJ1, neg_mul,
            Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 hst, neg_zero]
      | inr p =>
        simp only [Bmat, reduceCtorEq, ↓reduceIte, hJ1, neg_mul, Matrix.trace_neg,
          trace_prod3_zero hJ1 hJ2 hJ3 s p.val.1 p.val.2 (ne_of_lt p.property), neg_zero]
    | inr p =>
      cases b with
      | inl s =>
        simp only [Bmat, reduceCtorEq, ↓reduceIte]
        have htp : (J p.val.1 * J p.val.2).transpose = -(J p.val.1 * J p.val.2) :=
          hBmem (Sum.inr p)
        rw [htp, neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm,
          trace_prod3_zero hJ1 hJ2 hJ3 s p.val.1 p.val.2 (ne_of_lt p.property), neg_zero]
      | inr q =>
        by_cases hpq : p = q
        · subst hpq
          simp only [Bmat, ↓reduceIte]
          have hsq : (J p.val.1 * J p.val.2) * (J p.val.1 * J p.val.2) = -1 := by
            calc (J p.val.1 * J p.val.2) * (J p.val.1 * J p.val.2)
                = J p.val.1 * (J p.val.2 * J p.val.1) * J p.val.2 := by simp only [mul_assoc]
              _ = -(J p.val.1 * J p.val.1) * (J p.val.2 * J p.val.2) := by
                  rw [hJ3 p.val.2 p.val.1 (ne_of_gt p.property)]; simp [mul_neg, neg_mul, mul_assoc]
              _ = -1 := by rw [hJ2, hJ2]; simp [neg_mul, mul_neg]
          exact trace_mul_skew_self (hBmem (Sum.inr p)) hsq
        · have hne : (p.val.1, p.val.2) ≠ (q.val.1, q.val.2) := fun e => hpq (Subtype.ext e)
          simp only [Bmat, Sum.inr.injEq, hpq, ↓reduceIte]
          exact trace_prod4_zero hJ1 hJ2 hJ3 p.property q.property hne
  let B : BasisIdx → skewSub := fun a => ⟨Bmat a, hBmem a⟩
  have hli : LinearIndependent ℝ B := by
    refine Fintype.linearIndependent_iff.mpr fun g hg b => ?_
    have hval : ∑ a : BasisIdx, g a • Bmat a = 0 := by
      have := congrArg Subtype.val hg
      simpa [B] using this
    have ht : Matrix.trace ((∑ a : BasisIdx, g a • Bmat a).transpose * Bmat b) = 0 := by
      rw [hval, Matrix.transpose_zero, zero_mul, Matrix.trace_zero]
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Algebra.smul_mul_assoc,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hBorth] at ht
    simp at ht
    linarith
  have hspan : Submodule.span ℝ (Set.range B) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [card_BasisIdx, finrank_skewSub])
  let bas := Module.Basis.mk hli hspan.ge
  let g := bas.repr ⟨X, hX⟩
  have hXeq : X = ∑ a : BasisIdx, g a • Bmat a := by
    have h := congrArg Subtype.val (bas.sum_repr ⟨X, hX⟩)
    simp only [Finsupp.sum_fintype, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at h
    exact h.symm.trans (Finset.sum_congr rfl fun a _ => by
      change g a • (bas a).val = g a • Bmat a
      simp [bas, B])
  have hcoeff : ∀ b : BasisIdx, g b = Matrix.trace (X.transpose * Bmat b) / 8 := by
    intro b
    have ht := congrArg (fun M => Matrix.trace (M.transpose * Bmat b)) hXeq
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Algebra.smul_mul_assoc,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hBorth] at ht
    simp at ht
    linarith
  calc X = ∑ a : BasisIdx, g a • Bmat a := hXeq
    _ = ∑ a : BasisIdx, (Matrix.trace (X.transpose * Bmat a) / 8) • Bmat a :=
        Finset.sum_congr rfl fun a _ => by rw [hcoeff a]
    _ = _ := by rw [Fintype.sum_sum_type]

private lemma sum_Dterm_comm_zero {w : Fin 4 → Fin 4 → ℝ}
    {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0)
    (h012 : ∀ s : Fin 3, J ⟨s.val, by omega⟩ = M ⟨s.val, by omega⟩)
    (h3456 : ∀ a : Fin 4, J ⟨a.val + 3, by omega⟩ = ∑ b : Fin 4, w a b • M ⟨b.val + 3, by omega⟩)
    {X : Matrix (Fin 8) (Fin 8) ℝ} (hX : X.transpose = -X) (i j k l : Fin 8) :
    ∑ s : Fin 7, Dterm (J s * X - X * J s) (J s) i j k l = 0 := by
  let W : Matrix (Fin 4) (Fin 4) ℝ := fun a b => w a b
  have hWWt : W * W.transpose = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.one_apply]
    exact hw a b
  have hWtW : W.transpose * W = 1 := mul_eq_one_comm.mp hWWt
  have hpair_sum : ∀ (p q r t : Fin 8),
      ∑ s : Fin 7, J s p q * J s r t = ∑ s : Fin 7, M s p q * M s r t := by
    intro p q r t
    have hsplit : ∀ (f : Fin 7 → ℝ),
        ∑ s : Fin 7, f s = (∑ a : Fin 3, f ⟨a.val, by omega⟩) +
          (∑ a : Fin 4, f ⟨a.val + 3, by omega⟩) := fun f => by
      rw [Fin.sum_univ_seven, Fin.sum_univ_three, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
      change (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6) =
        (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5 + f 6)
      ring
    rw [hsplit, hsplit]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [h012 a]
    · simp_rw [h3456, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      have : (∑ b' : Fin 4, ∑ a : Fin 4, w a b * M ⟨b.val + 3, by omega⟩ p q *
            (w a b' * M ⟨b'.val + 3, by omega⟩ r t)) =
          ∑ b' : Fin 4, (∑ a : Fin 4, w a b * w a b') *
            (M ⟨b.val + 3, by omega⟩ p q * M ⟨b'.val + 3, by omega⟩ r t) :=
        Finset.sum_congr rfl fun b' _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]
      have hcol : ∀ b' : Fin 4, ∑ a : Fin 4, w a b * w a b' = if b = b' then 1 else 0 := fun b' => by
        have := congrFun (congrFun hWtW b) b'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.one_apply] at this
        exact this
      simp_rw [hcol]
      simp
  let R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ := fun a b c d =>
    3 * ((if a = d then 1 else 0) * (if b = c then 1 else 0) -
         (if b = d then 1 else 0) * (if a = c then 1 else 0)) +
    ∑ s : Fin 7, (0 : ℝ) * (J s a d * J s b c - J s b d * J s a c - 2 * (J s a b * J s c d))
  have hR_eq : ∀ a b c d : Fin 8,
      3 * ((if a = d then 1 else 0) * (if b = c then 1 else 0) -
           (if b = d then 1 else 0) * (if a = c then 1 else 0)) =
      ∑ s : Fin 7, (J s a d * J s b c - J s b d * J s a c - 2 * (J s a b * J s c d)) := by
    intro a b c d
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hpair_sum]
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using (R_sum_M a b c d).symm
  have hact1 := OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1.act_phi
    hX 0 (fun _ : Fin 7 => (1 : ℝ)) J
    (R := fun a b c d => ∑ s : Fin 7,
      (J s a d * J s b c - J s b d * J s a c - 2 * (J s a b * J s c d)))
    (fun a b c d => by simp) i j k l
  have hact2 := OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1.act_phi
    hX 3 (fun _ : Fin 7 => (0 : ℝ)) J
    (R := fun a b c d => 3 * ((if a = d then 1 else 0) * (if b = c then 1 else 0) -
      (if b = d then 1 else 0) * (if a = c then 1 else 0)))
    (fun a b c d => by simp) i j k l
  have heq : (∑ x : Fin 8, (X x i * (∑ s : Fin 7, (J s x l * J s j k - J s j l * J s x k -
        2 * (J s x j * J s k l))) +
      X x j * (∑ s : Fin 7, (J s i l * J s x k - J s x l * J s i k - 2 * (J s i x * J s k l))) +
      X x k * (∑ s : Fin 7, (J s i l * J s j x - J s j l * J s i x - 2 * (J s i j * J s x l))) +
      X x l * (∑ s : Fin 7, (J s i x * J s j k - J s j x * J s i k - 2 * (J s i j * J s k x))))) =
      0 := by
    convert hact2 using 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hR_eq]
    · simp
  simp only [one_mul] at hact1
  exact hact1.symm.trans heq

private lemma comm_J_J {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) (s t : Fin 7) :
    J s * J t - J t * J s = if s = t then 0 else (2 : ℝ) • (J s * J t) := by
  by_cases hst : s = t
  · subst hst; simp
  · simp only [hst, ↓reduceIte, hJ3 t s (Ne.symm hst), sub_neg_eq_add, two_smul]

private lemma comm_J_JJ {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ2 : ∀ s, J s * J s = -1) (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s u v : Fin 7) (huv : u ≠ v) :
    J s * (J u * J v) - (J u * J v) * J s =
      if s = u then -(2 : ℝ) • J v else if s = v then (2 : ℝ) • J u else 0 := by
  by_cases hsu : s = u
  · subst hsu
    simp only [↓reduceIte]
    have h1 : J s * (J s * J v) = -J v := by rw [← mul_assoc, hJ2, neg_mul, one_mul]
    have h2 : (J s * J v) * J s = J v := by
      rw [mul_assoc, hJ3 v s huv.symm, mul_neg, ← mul_assoc, hJ2, neg_mul, one_mul, neg_neg]
    rw [h1, h2]; ext i j; simp; ring
  · by_cases hsv : s = v
    · subst hsv
      simp only [hsu, ↓reduceIte]
      have h1 : J s * (J u * J s) = J u := by
        rw [← mul_assoc, hJ3 s u hsu, neg_mul, mul_assoc, hJ2, mul_neg, mul_one, neg_neg]
      have h2 : (J u * J s) * J s = -J u := by rw [mul_assoc, hJ2, mul_neg, mul_one]
      rw [h1, h2]; ext i j; simp; ring
    · simp only [hsu, hsv, ↓reduceIte]
      have hcomm : J s * (J u * J v) = (J u * J v) * J s := by
        calc J s * (J u * J v) = (J s * J u) * J v := by rw [mul_assoc]
          _ = -(J u * (J s * J v)) := by rw [hJ3 s u hsu]; simp [neg_mul, mul_assoc]
          _ = (J u * J v) * J s := by rw [hJ3 s v hsv]; simp [mul_neg, mul_assoc]
      rw [hcomm, sub_self]

private lemma contract_Dterm {K J M0 : Matrix (Fin 8) (Fin 8) ℝ}
    (hK : K.transpose = -K) (hJ : J.transpose = -J) (hM : M0.transpose = -M0) (i j : Fin 8) :
    (∑ k : Fin 8, ∑ l : Fin 8, Dterm K J i j k l * M0 k l) =
      2 * (K * M0 * J + J * M0 * K) i j -
      2 * Matrix.trace (J.transpose * M0) * K i j -
      2 * Matrix.trace (K.transpose * M0) * J i j := by
  have ht1 : (∑ k : Fin 8, ∑ l : Fin 8, K i l * J j k * M0 k l) = (K * M0 * J) i j := by
    calc (∑ k : Fin 8, ∑ l : Fin 8, K i l * J j k * M0 k l)
        = ∑ k : Fin 8, ∑ l : Fin 8, K i l * M0 l k * J k j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
            rw [skew_entry' hJ k j, skew_entry' hM l k]; ring
      _ = ∑ l : Fin 8, ∑ k : Fin 8, K i l * M0 l k * J k j := Finset.sum_comm
      _ = (K * M0 * J) i j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
  have ht2 : (∑ k : Fin 8, ∑ l : Fin 8, J i l * K j k * M0 k l) = (J * M0 * K) i j := by
    calc (∑ k : Fin 8, ∑ l : Fin 8, J i l * K j k * M0 k l)
        = ∑ k : Fin 8, ∑ l : Fin 8, J i l * M0 l k * K k j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
            rw [skew_entry' hK k j, skew_entry' hM l k]; ring
      _ = ∑ l : Fin 8, ∑ k : Fin 8, J i l * M0 l k * K k j := Finset.sum_comm
      _ = (J * M0 * K) i j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
  have ht3 : (∑ k : Fin 8, ∑ l : Fin 8, K j l * J i k * M0 k l) = -(J * M0 * K) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [skew_entry' hK l j]; ring
  have ht4 : (∑ k : Fin 8, ∑ l : Fin 8, J j l * K i k * M0 k l) = -(K * M0 * J) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [skew_entry' hJ l j]; ring
  have ht5 : (∑ k : Fin 8, ∑ l : Fin 8, J k l * M0 k l) = Matrix.trace (J.transpose * M0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have ht6 : (∑ k : Fin 8, ∑ l : Fin 8, K k l * M0 k l) = Matrix.trace (K.transpose * M0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  simp only [Dterm, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h5 : (∑ k : Fin 8, ∑ l : Fin 8, 2 * (K i j * (J k l * M0 k l))) =
      2 * Matrix.trace (J.transpose * M0) * K i j := by
    rw [← ht5, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h6 : (∑ k : Fin 8, ∑ l : Fin 8, 2 * (J i j * (K k l * M0 k l))) =
      2 * Matrix.trace (K.transpose * M0) * J i j := by
    rw [← ht6, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h56 : (∑ k : Fin 8, ∑ l : Fin 8,
      2 * (K i j * (J k l * M0 k l) + J i j * (K k l * M0 k l))) =
      2 * Matrix.trace (J.transpose * M0) * K i j +
      2 * Matrix.trace (K.transpose * M0) * J i j := by
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [h5, h6]
  have h12 : (∑ k : Fin 8, ∑ l : Fin 8, K i l * (J j k * M0 k l)) = (K * M0 * J) i j := by
    simpa [mul_assoc] using ht1
  have h22 : (∑ k : Fin 8, ∑ l : Fin 8, J i l * (K j k * M0 k l)) = (J * M0 * K) i j := by
    simpa [mul_assoc] using ht2
  have h32 : (∑ k : Fin 8, ∑ l : Fin 8, K j l * (J i k * M0 k l)) = -(J * M0 * K) i j := by
    simpa [mul_assoc] using ht3
  have h42 : (∑ k : Fin 8, ∑ l : Fin 8, J j l * (K i k * M0 k l)) = -(K * M0 * J) i j := by
    simpa [mul_assoc] using ht4
  rw [h12, h22, h32, h42]
  simp only [Matrix.add_apply]
  rw [h56]; simp only [mul_assoc]; ring

private lemma Dterm_add_left (K1 K2 J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) :
    Dterm (K1 + K2) J i j k l = Dterm K1 J i j k l + Dterm K2 J i j k l := by
  simp only [Dterm, Matrix.add_apply]; ring

private lemma Dterm_smul_left (r : ℝ) (K J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) :
    Dterm (r • K) J i j k l = r * Dterm K J i j k l := by
  simp only [Dterm, Matrix.smul_apply, smul_eq_mul]; ring

private lemma Dterm_sum_left {ι : Type*} (s : Finset ι) (K : ι → Matrix (Fin 8) (Fin 8) ℝ)
    (J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) :
    Dterm (∑ a ∈ s, K a) J i j k l = ∑ a ∈ s, Dterm (K a) J i j k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dterm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Dterm_add_left, ih]

private lemma contract_Dterm_JJ_r {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r s t : Fin 7) (hst : s ≠ t) (i j : Fin 8) :
    (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J t) (J s) i j k l * J r k l) =
      if r = s then -20 * (J s * J t) i j
      else if r = t then 0
      else 4 * (J r * J t) i j := by
  have hst_sk : (J s * J t).transpose = -(J s * J t) := by
    rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 t s hst.symm]
  rw [contract_Dterm hst_sk (hJ1 s) (hJ1 r) i j]
  by_cases hrs : r = s
  · subst hrs
    have h1 : (J r * J t) * J r * J r + J r * J r * (J r * J t) = -(2 : ℝ) • (J r * J t) := by
      rw [mul_assoc (J r * J t), hJ2 r, mul_neg, mul_one, neg_mul, one_mul]
      ext a b; simp; ring
    have htr1 : Matrix.trace ((J r).transpose * J r) = 8 := trace_mul_skew_self (hJ1 r) (hJ2 r)
    have htr2 : Matrix.trace ((J r * J t).transpose * J r) = 0 := by
      rw [hst_sk, neg_mul, Matrix.trace_neg, mul_assoc, hJ3 t r hst.symm, mul_neg, ← mul_assoc,
        hJ2 r, neg_mul, one_mul, Matrix.trace_neg, neg_neg, Matrix.trace_neg,
        trace_skew_zero (hJ1 t), neg_zero]
    rw [h1, htr1, htr2]; simp; ring
  · have htr1 : Matrix.trace ((J s).transpose * J r) = 0 := by
      rw [hJ1 s, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 (Ne.symm hrs), neg_zero]
    by_cases hrt : r = t
    · subst hrt
      have h1' : (J s * J r) * J r * J s + J s * J r * (J s * J r) = 0 := by
        calc (J s * J r) * J r * J s + J s * J r * (J s * J r)
            = J s * (J r * J r) * J s + J s * (J r * J s) * J r := by simp only [mul_assoc]
          _ = -(J s * J s) + J s * J s := by
              rw [hJ3 r s hrs]; simp only [hJ2 r, mul_neg, neg_mul, mul_one, mul_assoc, neg_neg]
          _ = 0 := neg_add_cancel _
      have htr2 : Matrix.trace ((J s * J r).transpose * J r) = 0 := by
        rw [hst_sk, neg_mul, Matrix.trace_neg, mul_assoc, hJ2 r, mul_neg, mul_one,
          Matrix.trace_neg, neg_neg, trace_skew_zero (hJ1 s)]
      simp only [hrs, ↓reduceIte, h1', htr1, htr2, Matrix.zero_apply]; ring
    · have h1 : (J s * J t) * J r * J s + J s * J r * (J s * J t) = (2 : ℝ) • (J r * J t) := by
        have ha : (J s * J t) * J r * J s = J r * J t := by
          calc (J s * J t) * J r * J s = -(J s * J r * (J t * J s)) := by
                rw [mul_assoc (J s) (J t) (J r), hJ3 t r (Ne.symm hrt)]; simp [mul_neg, mul_assoc]
            _ = J s * (J r * J s) * J t := by
                rw [hJ3 t s hst.symm]; simp [mul_neg, neg_mul, mul_assoc]
            _ = -(J s * J s) * (J r * J t) := by
                rw [hJ3 r s hrs]; simp [mul_neg, neg_mul, mul_assoc]
            _ = J r * J t := by rw [hJ2 s]; simp [neg_mul]
        have hb : J s * J r * (J s * J t) = J r * J t := by
          calc J s * J r * (J s * J t) = -(J r * (J s * J s) * J t) := by
                rw [hJ3 s r (Ne.symm hrs)]; simp [neg_mul, mul_assoc]
            _ = J r * J t := by rw [hJ2 s]; simp [mul_neg, neg_mul]
        rw [ha, hb, two_smul]
      have htr2 : Matrix.trace ((J s * J t).transpose * J r) = 0 := by
        rw [hst_sk, neg_mul, Matrix.trace_neg,
          Matrix.trace_mul_comm (J s * J t) (J r),
          trace_prod3_zero hJ1 hJ2 hJ3 r s t hst, neg_zero]
      simp only [hrs, hrt, ↓reduceIte, h1, htr1, htr2, Matrix.smul_apply, smul_eq_mul]; ring

private lemma contract_Dterm_J_r {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r u v : Fin 7) (huv : u ≠ v) (i j : Fin 8) :
    (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J u) (J v) i j k l * J r k l) =
      if r = u then -20 * J v i j
      else if r = v then -20 * J u i j
      else 0 := by
  rw [contract_Dterm (hJ1 u) (hJ1 v) (hJ1 r) i j]
  by_cases hru : r = u
  · subst hru
    have h1 : J r * J r * J v + J v * J r * J r = -(2 : ℝ) • J v := by
      rw [hJ2 r, neg_mul, one_mul, mul_assoc, hJ2 r, mul_neg, mul_one]; ext; simp; ring
    have htrv : Matrix.trace ((J v).transpose * J r) = 0 := by
      rw [hJ1 v, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 huv.symm, neg_zero]
    have htru : Matrix.trace ((J r).transpose * J r) = 8 := trace_mul_skew_self (hJ1 r) (hJ2 r)
    rw [h1, htrv, htru]; simp; ring
  · by_cases hrv : r = v
    · subst hrv
      have h1 : J u * J r * J r + J r * J r * J u = -(2 : ℝ) • J u := by
        rw [mul_assoc, hJ2 r, mul_neg, mul_one, neg_mul, one_mul]; ext; simp; ring
      have htrv : Matrix.trace ((J r).transpose * J r) = 8 := trace_mul_skew_self (hJ1 r) (hJ2 r)
      have htru : Matrix.trace ((J u).transpose * J r) = 0 := by
        rw [hJ1 u, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 huv, neg_zero]
      simp only [hru, ↓reduceIte, h1, htrv, htru, Matrix.smul_apply, smul_eq_mul]; ring
    · have h1 : J u * J r * J v + J v * J r * J u = 0 := by
        have h : J u * J r * J v = -(J v * J r * J u) := by
          calc J u * J r * J v = -(J r * (J u * J v)) := by
                rw [hJ3 u r (Ne.symm hru)]; simp [neg_mul, mul_assoc]
            _ = J r * (J v * J u) := by rw [hJ3 u v huv]; simp [mul_neg]
            _ = -(J v * J r * J u) := by
                rw [← mul_assoc, hJ3 r v hrv]; simp [neg_mul, mul_assoc]
        rw [h, neg_add_cancel]
      have htrv : Matrix.trace ((J v).transpose * J r) = 0 := by
        rw [hJ1 v, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 (Ne.symm hrv), neg_zero]
      have htru : Matrix.trace ((J u).transpose * J r) = 0 := by
        rw [hJ1 u, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 (Ne.symm hru), neg_zero]
      simp only [hru, hrv, ↓reduceIte, h1, htrv, htru, Matrix.zero_apply]; ring

private lemma trace_cyclic_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix (Fin 8) (Fin 8) ℝ)
    (hBsk : ∀ a, (B a).transpose = -B a)
    (hBorth : ∀ a b, Matrix.trace ((B a).transpose * B b) = if a = b then 8 else 0)
    (x : ι → Fin 8 → ℝ)
    (hcyc : ∀ q i j : Fin 8,
      (∑ a, x a q * B a i j) + (∑ a, x a i * B a j q) + (∑ a, x a j * B a q i) = 0)
    (c : ι) :
    (4 : ℝ) • x c + ∑ a, (B a * B c) *ᵥ x a = 0 := by
  ext q
  have hsum : ∑ i : Fin 8, ∑ j : Fin 8,
      ((∑ a, x a q * B a i j) + (∑ a, x a i * B a j q) + (∑ a, x a j * B a q i)) * B c i j = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hcyc q i j, zero_mul]
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, (∑ a, x a q * B a i j) * B c i j) = 8 * x c q := by
    simp_rw [Finset.sum_mul]
    have hsw : (∑ i : Fin 8, ∑ j : Fin 8, ∑ a, x a q * B a i j * B c i j) =
        ∑ a, x a q * Matrix.trace ((B a).transpose * B c) := by
      calc (∑ i : Fin 8, ∑ j : Fin 8, ∑ a, x a q * B a i j * B c i j)
          = ∑ i : Fin 8, ∑ a, ∑ j : Fin 8, x a q * B a i j * B c i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ i : Fin 8, ∑ j : Fin 8, x a q * (B a i j * B c i j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ a, x a q * Matrix.trace ((B a).transpose * B c) :=
            Finset.sum_congr rfl fun a _ => by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Finset.mul_sum]
              rw [Finset.sum_comm]
    rw [hsw]
    simp_rw [hBorth]
    simp; ring
  have h3 : (∑ i : Fin 8, ∑ j : Fin 8, (∑ a, x a j * B a q i) * B c i j) =
      ∑ a, ((B a * B c) *ᵥ x a) q := by
    simp_rw [Finset.sum_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc (∑ j : Fin 8, ∑ i : Fin 8, ∑ a, x a j * B a q i * B c i j)
        = ∑ a, ∑ j : Fin 8, ∑ i : Fin 8, B a q i * B c i j * x a j := by
          trans (∑ j : Fin 8, ∑ a, ∑ i : Fin 8, x a j * B a q i * B c i j)
          · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by ring
      _ = _ := rfl
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, (∑ a, x a i * B a j q) * B c i j) =
      ∑ a, ((B a * B c) *ᵥ x a) q := by
    rw [← h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [skew_entry' (hBsk a) j q, skew_entry' (hBsk c) i j]; ring
  simp only [add_mul, Finset.sum_add_distrib] at hsum
  rw [h1, h2, h3] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
  linarith

private lemma kill_scalar (d : Fin 7 → ℝ) (hd : ∑ s, d s = 0)
    (hnc : ∃ r t : Fin 7, d r ≠ d t)
    (hnot511 : ¬∃ r0 t0 : Fin 7, r0 ≠ t0 ∧ d r0 ≠ 0 ∧ d t0 = -d r0 ∧
      ∀ s : Fin 7, s ≠ r0 → s ≠ t0 → d s = 0)
    (v : Fin 7 → ℝ)
    (hsum : ∀ r, 7 * d r * v r = 6 * d r * (∑ t, v t) + ∑ t, d t * v t)
    (hpair : ∀ r t, r ≠ t → (6 * d r + d t) * v t + (6 * d t + d r) * v r = 0)
    (heq : ∀ r t, r ≠ t → d r = d t → d r * v t = 0)
    (t : Fin 7) :
    v t = 0 ∨ ((∃ lam : ℝ, ∀ s : Fin 7, s ≠ t → d s = lam) ∧
      ∀ r : Fin 7, r ≠ t → 6 * d r + d t = 0) := by
  let S : ℝ := ∑ s : Fin 7, v s
  let T : ℝ := ∑ s : Fin 7, d s * v s
  by_cases hz : ∃ r : Fin 7, d r = 0
  · obtain ⟨r0, hr0⟩ := hz
    have hT : T = 0 := by
      have h := hsum r0; rw [hr0] at h; dsimp only [T]; linarith
    have hv_nz : ∀ s : Fin 7, d s ≠ 0 → v s = 6 / 7 * S := by
      intro s hs
      have h := hsum s; change 7 * d s * v s = 6 * d s * S + T at h
      rw [hT, add_zero] at h
      have h' : d s * (7 * v s - 6 * S) = 0 := by linarith
      linarith [(mul_eq_zero.mp h').resolve_left hs]
    obtain ⟨r1, r2, hr12⟩ := hnc
    have hex_nz : ∃ s0 : Fin 7, d s0 ≠ 0 := by
      by_cases h : d r1 = 0
      · exact ⟨r2, fun h2 => hr12 (by rw [h, h2])⟩
      · exact ⟨r1, h⟩
    obtain ⟨s0, hs0⟩ := hex_nz
    have hv_z : ∀ s : Fin 7, d s = 0 → v s = -(1 / 7) * S := by
      intro s hs
      have hp := hpair s s0 (fun e => hs0 (by rw [← e, hs]))
      rw [hs, hv_nz s0 hs0] at hp
      have h' : d s0 * (6 * v s + 6 / 7 * S) = 0 := by linarith
      linarith [(mul_eq_zero.mp h').resolve_left hs0]
    let NZ : Finset (Fin 7) := Finset.univ.filter (fun s => d s ≠ 0)
    have hS_eq : ((NZ.card : ℝ) - 2) * S = 0 := by
      have h1 : ∑ s ∈ NZ, v s = (NZ.card : ℝ) * (6 / 7 * S) := by
        rw [Finset.sum_congr rfl fun s hs => hv_nz s (Finset.mem_filter.mp hs).2,
          Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ s ∈ NZᶜ, v s = (NZᶜ.card : ℝ) * (-(1 / 7) * S) := by
        rw [Finset.sum_congr rfl fun s hs => hv_z s (by
          simp only [NZ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hs; exact hs), Finset.sum_const, nsmul_eq_mul]
      have hc : (NZ.card : ℝ) + (NZᶜ.card : ℝ) = 7 := by
        have := Finset.card_add_card_compl NZ
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hsplit : S = ∑ s ∈ NZ, v s + ∑ s ∈ NZᶜ, v s := by
        dsimp only [S]; rw [← Finset.sum_add_sum_compl NZ v]
      rw [h1, h2] at hsplit; linear_combination -hsplit + (1 / 7 * S) * hc
    have hS0 : S = 0 := by
      by_contra hSne
      have hcard2R : (NZ.card : ℝ) = 2 := by
        linarith [(mul_eq_zero.mp hS_eq).resolve_right hSne]
      have hcard2 : NZ.card = 2 := by exact_mod_cast hcard2R
      obtain ⟨a, b, hab, hNZ⟩ := Finset.card_eq_two.mp hcard2
      have hda : d a ≠ 0 := by
        have : a ∈ NZ := by rw [hNZ]; simp
        exact (Finset.mem_filter.mp this).2
      have hother : ∀ s : Fin 7, s ≠ a → s ≠ b → d s = 0 := by
        intro s hsa hsb; by_contra hs
        have : s ∈ NZ := by simp [NZ, hs]
        rw [hNZ] at this; simp [hsa, hsb] at this
      have hsum_ab : d a + d b = 0 := by
        have h : ∑ s ∈ ({a, b} : Finset (Fin 7)), d s = ∑ s : Fin 7, d s := by
          rw [← hNZ]
          refine Finset.sum_subset (Finset.subset_univ NZ) fun s _ hs => ?_
          simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
          exact hs
        rw [Finset.sum_pair hab, hd] at h; exact h
      exact hnot511 ⟨a, b, hab, hda, by linarith, hother⟩
    left
    by_cases ht0 : d t = 0
    · rw [hv_z t ht0, hS0, mul_zero]
    · rw [hv_nz t ht0, hS0, mul_zero]
  · push Not at hz
    have hPQ : ∀ r u : Fin 7, r ≠ u →
        (21 * (d r + d u) * d r * d u) * S +
        (3 * (d r + d u) ^ 2 - 5 * d r * d u) * T = 0 := by
      intro r u hru
      have h1 := hsum r; change 7 * d r * v r = 6 * d r * S + T at h1
      have h2 := hsum u; change 7 * d u * v u = 6 * d u * S + T at h2
      have h3 := hpair r u hru
      have hc : 2 * ((21 * (d r + d u) * d r * d u) * S +
          (3 * (d r + d u) ^ 2 - 5 * d r * d u) * T) = 0 := by
        linear_combination -((6 * d r + d u) * d r * h2) - (6 * d u + d r) * d u * h1 +
          7 * d r * d u * h3
      linarith
    by_cases hS0 : S = 0
    · obtain ⟨r1, r2, hr12⟩ := hnc
      have hq := hPQ r1 r2 (fun e => hr12 (by rw [e]))
      rw [hS0, mul_zero, zero_add] at hq
      have hQpos : 0 < 3 * (d r1 + d r2) ^ 2 - 5 * d r1 * d r2 := by
        nlinarith [sq_nonneg (d r1 + d r2), sq_pos_of_ne_zero (hz r1), sq_pos_of_ne_zero (hz r2)]
      have hT0 : T = 0 := (mul_eq_zero.mp hq).resolve_left (ne_of_gt hQpos)
      have h := hsum t; change 7 * d t * v t = 6 * d t * S + T at h
      rw [hS0, hT0] at h
      left; exact (mul_eq_zero.mp (by linarith : d t * v t = 0)).resolve_left (hz t)
    · have htwo : ∀ r u : Fin 7, d r ≠ d u → ∀ s : Fin 7, d s = d r ∨ d s = d u := by
        intro r u hru s
        by_contra hs; push Not at hs
        have h1 := hPQ r u (fun e => hru (by rw [e]))
        have h2 := hPQ r s (fun e => hs.1 (by rw [e]))
        have h3 := hPQ u s (fun e => hs.2 (by rw [e]))
        by_cases hT0 : T = 0
        · rw [hT0, mul_zero, add_zero] at h1 h2
          have hp1 : (d r + d u) * d r * d u = 0 := by
            linarith [(mul_eq_zero.mp h1).resolve_right hS0]
          have hp2 : (d r + d s) * d r * d s = 0 := by
            linarith [(mul_eq_zero.mp h2).resolve_right hS0]
          have hsum1 : d r + d u = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hp1).resolve_right (hz u))).resolve_right (hz r)
          have hsum2 : d r + d s = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hp2).resolve_right (hz s))).resolve_right (hz r)
          exact hs.2 (by linarith)
        · have hH : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → d b ≠ d c →
              3 * d a ^ 2 + 3 * d a * d b + 3 * d a * d c - 2 * d b * d c = 0 := by
            intro a b c hab hac _ hdbc
            have ha1 := hPQ a b hab
            have ha2 := hPQ a c hac
            have hdet : (21 * (d a + d b) * d a * d b) * (3 * (d a + d c) ^ 2 - 5 * d a * d c) -
                (21 * (d a + d c) * d a * d c) * (3 * (d a + d b) ^ 2 - 5 * d a * d b) = 0 := by
              have hc : T * ((21 * (d a + d b) * d a * d b) * (3 * (d a + d c) ^ 2 - 5 * d a * d c) -
                  (21 * (d a + d c) * d a * d c) * (3 * (d a + d b) ^ 2 - 5 * d a * d b)) = 0 := by
                linear_combination (21 * (d a + d b) * d a * d b) * ha2 -
                  (21 * (d a + d c) * d a * d c) * ha1
              exact (mul_eq_zero.mp hc).resolve_left hT0
            have hfac : 21 * d a ^ 2 * (d b - d c) *
                (3 * d a ^ 2 + 3 * d a * d b + 3 * d a * d c - 2 * d b * d c) = 0 := by
              linear_combination hdet
            have hne1 : 21 * d a ^ 2 * (d b - d c) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz a))) (sub_ne_zero.mpr hdbc)
            exact (mul_eq_zero.mp hfac).resolve_left hne1
          have hne_ru : r ≠ u := fun e => hru (by rw [e])
          have hne_rs : r ≠ s := fun e => hs.1 (by rw [e])
          have hne_us : u ≠ s := fun e => hs.2 (by rw [e])
          have H1 := hH r u s hne_ru hne_rs hne_us hs.2.symm
          have H2 := hH u r s hne_ru.symm hne_us hne_rs hs.1.symm
          have H3 := hH s r u hne_rs.symm hne_us.symm hne_ru hru
          have hL1 : 3 * d r + 3 * d u + 5 * d s = 0 := by
            have : (d r - d u) * (3 * d r + 3 * d u + 5 * d s) = 0 := by
              linear_combination H1 - H2
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hru)
          have hL2 : 3 * d r + 5 * d u + 3 * d s = 0 := by
            have : (d r - d s) * (3 * d r + 5 * d u + 3 * d s) = 0 := by
              linear_combination H1 - H3
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs.1.symm)
          exact hs.2 (by linarith)
      obtain ⟨r1, r2, hr12⟩ := hnc
      let A : Finset (Fin 7) := Finset.univ.filter (fun s => d s = d r1)
      let B : Finset (Fin 7) := Finset.univ.filter (fun s => d s = d r2)
      have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun s _ h1 h2 => hr12 (by rw [← h1, h2])
      have hAB_union : A ∪ B = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
        exact htwo r1 r2 hr12 s
      have hcard : A.card + B.card = 7 := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]; decide
      have hsum_AB : (A.card : ℝ) * d r1 + (B.card : ℝ) * d r2 = 0 := by
        have h1 : ∑ s ∈ A, d s = (A.card : ℝ) * d r1 := by
          rw [Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2,
            Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ s ∈ B, d s = (B.card : ℝ) * d r2 := by
          rw [Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2,
            Finset.sum_const, nsmul_eq_mul]
        rw [← h1, ← h2, ← Finset.sum_union hAB_disj, hAB_union, hd]
      have hkill_ge2 : ∀ (S : Finset (Fin 7)) (c : ℝ), c ≠ 0 → 2 ≤ S.card →
          (∀ s ∈ S, d s = c) → ∀ s ∈ S, v s = 0 := by
        intro S c hc h2S hS_eq s hs
        have hex : ∃ u ∈ S, u ≠ s := Finset.exists_mem_ne (by omega) s
        obtain ⟨u, hu, hus⟩ := hex
        exact (mul_eq_zero.mp (heq u s hus (by rw [hS_eq u hu, hS_eq s hs]))).resolve_left
          (by rwa [hS_eq u hu])
      by_cases hA2 : 2 ≤ A.card
      · by_cases hB2 : 2 ≤ B.card
        · left
          rcases htwo r1 r2 hr12 t with ht1 | ht2
          · exact hkill_ge2 A (d r1) (hz r1) hA2 (fun s hs => (Finset.mem_filter.mp hs).2) t
              (by simp [A, ht1])
          · exact hkill_ge2 B (d r2) (hz r2) hB2 (fun s hs => (Finset.mem_filter.mp hs).2) t
              (by simp [B, ht2])
        · have hB1 : B.card = 1 := by
            have : r2 ∈ B := by simp [B]
            have : 1 ≤ B.card := Finset.card_pos.mpr ⟨r2, this⟩
            omega
          have hA6 : A.card = 6 := by omega
          have h61 : 6 * d r1 + d r2 = 0 := by
            rw [hA6, hB1] at hsum_AB; norm_num at hsum_AB; linarith
          rcases htwo r1 r2 hr12 t with ht1 | ht2
          · left
            exact hkill_ge2 A (d r1) (hz r1) hA2 (fun s hs => (Finset.mem_filter.mp hs).2) t
              (by simp [A, ht1])
          · right
            have htB : t ∈ B := by simp [B, ht2]
            have hBeq : ∀ s ∈ B, s = t := by
              intro s hs
              exact Finset.card_le_one.mp (by omega : B.card ≤ 1) s hs t htB
            have hotherA : ∀ s : Fin 7, s ≠ t → d s = d r1 := fun s hs =>
              (htwo r1 r2 hr12 s).resolve_right (fun h2 => hs (hBeq s (by simp [B, h2])))
            exact ⟨⟨d r1, hotherA⟩, fun r hr => by rw [hotherA r hr, ht2, h61]⟩
      · have hA1 : A.card = 1 := by
          have : r1 ∈ A := by simp [A]
          have : 1 ≤ A.card := Finset.card_pos.mpr ⟨r1, this⟩
          omega
        have hB6 : B.card = 6 := by omega
        have h61 : 6 * d r2 + d r1 = 0 := by
          rw [hA1, hB6] at hsum_AB; norm_num at hsum_AB; linarith
        rcases htwo r1 r2 hr12 t with ht1 | ht2
        · right
          have htA : t ∈ A := by simp [A, ht1]
          have hAeq : ∀ s ∈ A, s = t := by
            intro s hs
            exact Finset.card_le_one.mp (by omega : A.card ≤ 1) s hs t htA
          have hotherB : ∀ s : Fin 7, s ≠ t → d s = d r2 := fun s hs =>
            (htwo r1 r2 hr12 s).resolve_left (fun h1 => hs (hAeq s (by simp [A, h1])))
          exact ⟨⟨d r2, hotherB⟩, fun r hr => by rw [hotherB r hr, ht1, h61]⟩
        · left
          exact hkill_ge2 B (d r2) (hz r2) (by omega) (fun s hs => (Finset.mem_filter.mp hs).2) t
            (by simp [B, ht2])

private lemma sub_trace_eq {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r : Fin 7) (y z : Fin 7 → Fin 8 → ℝ)
    (hcyc : ∀ q i j : Fin 8,
      (∑ t ∈ Finset.univ.erase r, (y t q * J t i j + z t q * (J r * J t) i j)) +
      (∑ t ∈ Finset.univ.erase r, (y t i * J t j q + z t i * (J r * J t) j q)) +
      (∑ t ∈ Finset.univ.erase r, (y t j * J t q i + z t j * (J r * J t) q i)) = 0) :
    (∀ t : Fin 7, t ≠ r → J t *ᵥ y t + (J r * J t) *ᵥ z t = 0) ∧
    (∑ t ∈ Finset.univ.erase r, (J r * J t) *ᵥ z t = 0) := by
  let ι := { t : Fin 7 // t ≠ r } ⊕ { t : Fin 7 // t ≠ r }
  let B : ι → Matrix (Fin 8) (Fin 8) ℝ := fun a =>
    match a with
    | Sum.inl t => J t.val
    | Sum.inr t => J r * J t.val
  let x : ι → Fin 8 → ℝ := fun a =>
    match a with
    | Sum.inl t => y t.val
    | Sum.inr t => z t.val
  have hBsk : ∀ a : ι, (B a).transpose = -B a := by
    intro a; cases a with
    | inl t => exact hJ1 t.val
    | inr t =>
      show (J r * J t.val).transpose = -(J r * J t.val)
      rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 t.val r t.property]
  have hBorth : ∀ a b : ι, Matrix.trace ((B a).transpose * B b) = if a = b then 8 else 0 := by
    intro a b
    have hrt : ∀ (s : Fin 7), s ≠ r →
        (J r * J s) * (J r * J s) = -1 := fun s hsr => by
      calc (J r * J s) * (J r * J s) = J r * (J s * J r) * J s := by simp only [mul_assoc]
        _ = -(J r * J r) * (J s * J s) := by rw [hJ3 s r hsr]; simp [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [hJ2 r, hJ2 s]; simp [neg_mul, mul_neg]
    cases a with
    | inl s =>
      cases b with
      | inl t =>
        by_cases hst : s = t
        · subst hst; simpa only [B, ↓reduceIte] using trace_mul_skew_self (hJ1 s.val) (hJ2 s.val)
        · have hst' : s.val ≠ t.val := fun e => hst (Subtype.ext e)
          have hinl : (Sum.inl s : ι) ≠ Sum.inl t := fun e => hst (Sum.inl.inj e)
          simp only [B, if_neg hinl, hJ1, neg_mul, Matrix.trace_neg,
            trace_prod2_zero hJ2 hJ3 hst', neg_zero]
      | inr t =>
        simp only [B, reduceCtorEq, ↓reduceIte, hJ1, neg_mul, Matrix.trace_neg,
          trace_prod3_zero hJ1 hJ2 hJ3 s.val r t.val t.property.symm, neg_zero]
    | inr s =>
      cases b with
      | inl t =>
        simp only [B, reduceCtorEq, ↓reduceIte]
        rw [hBsk (Sum.inr s), neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm,
          trace_prod3_zero hJ1 hJ2 hJ3 t.val r s.val s.property.symm, neg_zero]
      | inr t =>
        by_cases hst : s = t
        · subst hst
          simpa only [B, ↓reduceIte] using trace_mul_skew_self (hBsk (Sum.inr s)) (hrt s.val s.property)
        · have hst' : s.val ≠ t.val := fun e => hst (Subtype.ext e)
          have hinr : (Sum.inr s : ι) ≠ Sum.inr t := fun e => hst (Sum.inr.inj e)
          simp only [B, if_neg hinr]
          have hprod : (J r * J s.val) * (J r * J t.val) = J s.val * J t.val := by
            calc (J r * J s.val) * (J r * J t.val)
                = J r * (J s.val * J r) * J t.val := by simp only [mul_assoc]
              _ = -(J r * J r) * (J s.val * J t.val) := by
                  rw [hJ3 s.val r s.property]; simp only [mul_neg, neg_mul, mul_assoc]
              _ = J s.val * J t.val := by rw [hJ2 r]; simp only [neg_mul, one_mul, neg_neg]
          rw [hBsk (Sum.inr s), neg_mul, Matrix.trace_neg, hprod,
            trace_prod2_zero hJ2 hJ3 hst', neg_zero]
  have hsum_eq : ∀ q i j : Fin 8,
      (∑ a : ι, x a q * B a i j) =
      ∑ t ∈ Finset.univ.erase r, (y t q * J t i j + z t q * (J r * J t) i j) := by
    intro q i j
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [x, B, Finset.sum_subtype (Finset.univ.erase r) (p := fun t => t ≠ r)
      (by intro t; simp)]
  have hvec : ∀ c : ι, (4 : ℝ) • x c + ∑ a : ι, (B a * B c) *ᵥ x a = 0 :=
    trace_cyclic_vec B hBsk hBorth x (fun q i j => by
      simp_rw [hsum_eq]; exact hcyc q i j)
  let u : Fin 7 → Fin 8 → ℝ := fun t => J t *ᵥ y t
  let v : Fin 7 → Fin 8 → ℝ := fun t => (J r * J t) *ᵥ z t
  let Y : Fin 8 → ℝ := ∑ t ∈ Finset.univ.erase r, u t
  let Z : Fin 8 → ℝ := ∑ t ∈ Finset.univ.erase r, v t
  have hJ_mul_eq : ∀ (s t : Fin 7), s ≠ r → t ≠ r →
      (J t * (J s * J t)) = if s = t then -J t else J s := by
    intro s t hsr htr
    by_cases hst : s = t
    · subst hst; simp [mul_assoc, hJ2]
    · simp only [hst, ↓reduceIte]
      rw [hJ3 s t hst, mul_neg, ← mul_assoc, hJ2, neg_mul, one_mul, neg_neg]
  have hJ_mul_rt : ∀ (s t : Fin 7), s ≠ r → t ≠ r →
      J t * ((J r * J s) * J t) = if s = t then J r * J t else -(J r * J s) := by
    intro s t hsr htr
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte]
      calc J s * ((J r * J s) * J s) = J s * (J r * (J s * J s)) := by simp only [mul_assoc]
        _ = -(J s * J r) := by rw [hJ2 s]; simp only [mul_neg, mul_one]
        _ = J r * J s := by rw [hJ3 s r hsr]; simp only [neg_neg]
    · simp only [hst, ↓reduceIte]
      calc J t * ((J r * J s) * J t)
          = (J t * J r) * (J s * J t) := by simp only [mul_assoc]
        _ = -(J r * (J t * J s) * J t) := by rw [hJ3 t r htr]; simp only [neg_mul, mul_neg, mul_assoc]
        _ = J r * J s * (J t * J t) := by rw [hJ3 t s (Ne.symm hst)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = -(J r * J s) := by rw [hJ2 t]; simp only [mul_neg, mul_one]
  have hJ_rt_t : ∀ (s t : Fin 7), s ≠ r → t ≠ r →
      (J r * J t) * (J s * (J r * J t)) = if s = t then J t else -J s := by
    intro s t hsr htr
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      calc (J r * J s) * (J s * (J r * J s))
          = J r * (J s * J s) * J r * J s := by simp only [mul_assoc]
        _ = -(J r * J r) * J s := by rw [hJ2 s]; simp only [mul_neg, neg_mul, mul_one, mul_assoc]
        _ = J s := by rw [hJ2 r]; simp only [neg_neg, one_mul]
    · simp only [hst, ↓reduceIte]
      have hcomm : J s * (J r * J t) = (J r * J t) * J s := by
        calc J s * (J r * J t) = (J s * J r) * J t := by rw [mul_assoc]
          _ = -(J r * (J s * J t)) := by rw [hJ3 s r hsr]; simp only [neg_mul, mul_assoc]
          _ = (J r * J t) * J s := by rw [hJ3 s t hst]; simp only [mul_neg, neg_neg, mul_assoc]
      rw [hcomm, ← mul_assoc]
      have hsq : (J r * J t) * (J r * J t) = -1 := by
        calc (J r * J t) * (J r * J t) = J r * (J t * J r) * J t := by simp only [mul_assoc]
          _ = -(J r * J r) * (J t * J t) := by rw [hJ3 t r htr]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -1 := by rw [hJ2 r, hJ2 t]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
      rw [hsq, neg_mul, one_mul]
  have hJ_rt_rt : ∀ (s t : Fin 7), s ≠ r → t ≠ r →
      (J r * J t) * ((J r * J s) * (J r * J t)) = if s = t then -(J r * J t) else J r * J s := by
    intro s t hsr htr
    have hsq : (J r * J t) * (J r * J t) = -1 := by
      calc (J r * J t) * (J r * J t) = J r * (J t * J r) * J t := by simp only [mul_assoc]
        _ = -(J r * J r) * (J t * J t) := by rw [hJ3 t r htr]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [hJ2 r, hJ2 t]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte]; rw [mul_assoc, hsq, mul_neg, mul_one, mul_neg]
    · simp only [hst, ↓reduceIte]
      have hanti : (J r * J s) * (J r * J t) = -((J r * J t) * (J r * J s)) := by
        calc (J r * J s) * (J r * J t) = J r * (J s * J r) * J t := by simp only [mul_assoc]
          _ = -(J r * J r) * (J s * J t) := by rw [hJ3 s r hsr]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = J s * J t := by rw [hJ2 r]; simp only [neg_mul, one_mul, neg_neg]
          _ = -(J t * J s) := hJ3 s t hst
          _ = -(-(J r * J r) * (J t * J s)) := by rw [hJ2 r]; simp only [neg_mul, one_mul, neg_neg]
          _ = -(J r * (J t * J r) * J s) := by rw [hJ3 t r htr]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -((J r * J t) * (J r * J s)) := by simp only [mul_assoc]
      rw [hanti, mul_neg, ← mul_assoc, hsq, neg_mul, one_mul, neg_neg]
  have hsplit_ι : ∀ (M : Matrix (Fin 8) (Fin 8) ℝ) (c : ι),
      (∑ a : ι, (M * (B a * B c)) *ᵥ x a) =
      (∑ s ∈ Finset.univ.erase r, (M * (J s * B c)) *ᵥ y s) +
      (∑ s ∈ Finset.univ.erase r, (M * ((J r * J s) * B c)) *ᵥ z s) := by
    intro M c
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.erase r) (p := fun s => s ≠ r) (by intro s; simp)
        (fun s => (M * (J s * B c)) *ᵥ y s) |>.symm
    · exact Finset.sum_subtype (Finset.univ.erase r) (p := fun s => s ≠ r) (by intro s; simp)
        (fun s => (M * ((J r * J s) * B c)) *ᵥ z s) |>.symm
  have heq1 : ∀ t : Fin 7, t ≠ r → (2 : ℝ) • u t + (2 : ℝ) • v t + Y - Z = 0 := by
    intro t htr
    have h := congrArg (J t *ᵥ ·) (hvec (Sum.inl ⟨t, htr⟩))
    simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec] at h
    rw [hsplit_ι (J t) (Sum.inl ⟨t, htr⟩)] at h
    change (4 : ℝ) • u t +
      ((∑ s ∈ Finset.univ.erase r, (J t * (J s * J t)) *ᵥ y s) +
       (∑ s ∈ Finset.univ.erase r, (J t * ((J r * J s) * J t)) *ᵥ z s)) = 0 at h
    have hsum1 : (∑ s ∈ Finset.univ.erase r, (J t * (J s * J t)) *ᵥ y s) = Y - (2 : ℝ) • u t := by
      have ht : ∀ s ∈ Finset.univ.erase r,
          (J t * (J s * J t)) *ᵥ y s = u s - if s = t then (2 : ℝ) • u t else 0 := by
        intro s hs
        rw [hJ_mul_eq s t (Finset.ne_of_mem_erase hs) htr]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, u, Matrix.neg_mulVec]; ext i; simp; ring
        · simp only [hst, ↓reduceIte, u, sub_zero]
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
      simp [Y, Finset.mem_erase, htr]
    have hsum2 : (∑ s ∈ Finset.univ.erase r, (J t * ((J r * J s) * J t)) *ᵥ z s) =
        (2 : ℝ) • v t - Z := by
      have ht : ∀ s ∈ Finset.univ.erase r,
          (J t * ((J r * J s) * J t)) *ᵥ z s = (if s = t then (2 : ℝ) • v t else 0) - v s := by
        intro s hs
        rw [hJ_mul_rt s t (Finset.ne_of_mem_erase hs) htr]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, v]; ext i; simp; ring
        · simp only [hst, ↓reduceIte, v, Matrix.neg_mulVec, zero_sub]
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
      simp [Z, Finset.mem_erase, htr]
    rw [hsum1, hsum2] at h
    ext i; have := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  have heq2 : ∀ t : Fin 7, t ≠ r → (2 : ℝ) • u t + (2 : ℝ) • v t + Z - Y = 0 := by
    intro t htr
    have h := congrArg ((J r * J t) *ᵥ ·) (hvec (Sum.inr ⟨t, htr⟩))
    simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec] at h
    rw [hsplit_ι (J r * J t) (Sum.inr ⟨t, htr⟩)] at h
    change (4 : ℝ) • v t +
      ((∑ s ∈ Finset.univ.erase r, ((J r * J t) * (J s * (J r * J t))) *ᵥ y s) +
       (∑ s ∈ Finset.univ.erase r, ((J r * J t) * ((J r * J s) * (J r * J t))) *ᵥ z s)) = 0 at h
    have hsum1 : (∑ s ∈ Finset.univ.erase r, ((J r * J t) * (J s * (J r * J t))) *ᵥ y s) =
        (2 : ℝ) • u t - Y := by
      have ht : ∀ s ∈ Finset.univ.erase r,
          ((J r * J t) * (J s * (J r * J t))) *ᵥ y s =
            (if s = t then (2 : ℝ) • u t else 0) - u s := by
        intro s hs
        rw [hJ_rt_t s t (Finset.ne_of_mem_erase hs) htr]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, u]; ext i; simp; ring
        · simp only [hst, ↓reduceIte, u, Matrix.neg_mulVec, zero_sub]
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
      simp [Y, Finset.mem_erase, htr]
    have hsum2 : (∑ s ∈ Finset.univ.erase r, ((J r * J t) * ((J r * J s) * (J r * J t))) *ᵥ z s) =
        Z - (2 : ℝ) • v t := by
      have ht : ∀ s ∈ Finset.univ.erase r,
          ((J r * J t) * ((J r * J s) * (J r * J t))) *ᵥ z s =
            v s - if s = t then (2 : ℝ) • v t else 0 := by
        intro s hs
        rw [hJ_rt_rt s t (Finset.ne_of_mem_erase hs) htr]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, v, Matrix.neg_mulVec]; ext i; simp; ring
        · simp only [hst, ↓reduceIte, v, sub_zero]
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
      simp [Z, Finset.mem_erase, htr]
    rw [hsum1, hsum2] at h
    ext i; have := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  have hYZ : Y = Z := by
    let t0 : Fin 7 := if r = 0 then 1 else 0
    have ht0 : t0 ≠ r := by
      by_cases h : r = 0
      · simp [t0, h]
      · simp [t0, h]; exact Ne.symm h
    ext i
    have h1 := congrFun (heq1 t0 ht0) i
    have h2 := congrFun (heq2 t0 ht0) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    linarith
  have huv : ∀ t : Fin 7, t ≠ r → u t + v t = 0 := by
    intro t htr
    ext i
    have h1 := congrFun (heq1 t htr) i
    rw [hYZ] at h1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    linarith
  refine ⟨huv, ?_⟩
  have hZneg : Z = -Y := by
    show (∑ t ∈ Finset.univ.erase r, v t) = -(∑ t ∈ Finset.univ.erase r, u t)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t ht =>
      eq_neg_of_add_eq_zero_right (huv t (Finset.ne_of_mem_erase ht))
  ext i
  have h1 := congrFun hYZ i
  have h2 := congrFun hZneg i
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

private lemma contract_Dterm_JJ_rt {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r t s u : Fin 7) (hrt : r ≠ t) (hsu : s ≠ u) (i j : Fin 8) :
    (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J u) (J s) i j k l * (J r * J t) k l) =
      if u = r then (if s = t then 20 else -4) * J t i j
      else if u = t then (if s = r then -20 else 4) * J r i j
      else 0 := by
  have hMsk : (J r * J t).transpose = -(J r * J t) := by
    rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 t r hrt.symm]
  have hKsk : (J s * J u).transpose = -(J s * J u) := by
    rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 u s hsu.symm]
  have hMsq : (J r * J t) * (J r * J t) = -1 := by
    calc (J r * J t) * (J r * J t) = J r * (J t * J r) * J t := by simp only [mul_assoc]
      _ = -(J r * J r) * (J t * J t) := by rw [hJ3 t r hrt.symm]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [hJ2 r, hJ2 t]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
  rw [contract_Dterm hKsk (hJ1 s) hMsk i j]
  have htrJ : Matrix.trace ((J s).transpose * (J r * J t)) = 0 := by
    rw [hJ1 s, neg_mul, Matrix.trace_neg, trace_prod3_zero hJ1 hJ2 hJ3 s r t hrt, neg_zero]
  have hcomm_M : ∀ x : Fin 7,
      (J r * J t) * J x = (if x = r ∨ x = t then -(1 : ℝ) else 1) • (J x * (J r * J t)) := by
    intro x
    by_cases hxr : x = r
    · subst hxr; simp only [true_or, ↓reduceIte, neg_smul, one_smul]
      rw [mul_assoc, hJ3 t x hrt.symm, mul_neg, ← mul_assoc]
    · by_cases hxt : x = t
      · subst hxt; simp only [or_true, ↓reduceIte, neg_smul, one_smul]
        calc (J r * J x) * J x = J r * (J x * J x) := by rw [mul_assoc]
          _ = -J r := by rw [hJ2 x, mul_neg, mul_one]
          _ = (J x * J x) * J r := by rw [hJ2 x, neg_mul, one_mul]
          _ = -(J x * (J r * J x)) := by rw [mul_assoc, hJ3 x r hrt.symm, mul_neg]
      · simp only [hxr, hxt, or_self, ↓reduceIte, one_smul]
        calc (J r * J t) * J x = J r * (J t * J x) := by rw [mul_assoc]
          _ = -(J r * (J x * J t)) := by rw [hJ3 t x (Ne.symm hxt)]; simp only [mul_neg]
          _ = J x * (J r * J t) := by rw [← mul_assoc, hJ3 r x (Ne.symm hxr)]; simp only [neg_mul, neg_neg, mul_assoc]
  have hprod : (J s * J u) * (J r * J t) * J s + J s * (J r * J t) * (J s * J u) =
      (if s = r ∨ s = t then -(1 : ℝ) else 1) • (J u * (J r * J t) - (J r * J t) * J u) := by
    have ht1 : (J s * J u) * (J r * J t) * J s =
        (if s = r ∨ s = t then -(1 : ℝ) else 1) • (J u * (J r * J t)) := by
      have hsus : J s * J u * J s = J u := by
        rw [mul_assoc, hJ3 u s hsu.symm, mul_neg, ← mul_assoc, hJ2 s, neg_mul, one_mul, neg_neg]
      by_cases hs : s = r ∨ s = t
      · simp only [hs, ↓reduceIte, neg_smul, one_smul]
        calc (J s * J u) * (J r * J t) * J s = (J s * J u) * ((J r * J t) * J s) := by simp only [mul_assoc]
          _ = -((J s * J u) * (J s * (J r * J t))) := by
              have := hcomm_M s; simp only [hs, ↓reduceIte, neg_smul, one_smul] at this; rw [this, mul_neg]
          _ = -((J s * J u * J s) * (J r * J t)) := by simp only [mul_assoc]
          _ = -(J u * (J r * J t)) := by rw [hsus]
      · simp only [hs, ↓reduceIte, one_smul]
        calc (J s * J u) * (J r * J t) * J s = (J s * J u) * ((J r * J t) * J s) := by simp only [mul_assoc]
          _ = (J s * J u) * (J s * (J r * J t)) := by
              have := hcomm_M s; simp only [hs, ↓reduceIte, one_smul] at this; rw [this]
          _ = (J s * J u * J s) * (J r * J t) := by simp only [mul_assoc]
          _ = J u * (J r * J t) := by rw [hsus]
    have ht2 : J s * (J r * J t) * (J s * J u) =
        -((if s = r ∨ s = t then -(1 : ℝ) else 1) • ((J r * J t) * J u)) := by
      by_cases hs : s = r ∨ s = t
      · simp only [hs, ↓reduceIte, neg_smul, one_smul, neg_neg]
        calc J s * (J r * J t) * (J s * J u) = J s * ((J r * J t) * J s) * J u := by simp only [mul_assoc]
          _ = -(J s * (J s * (J r * J t)) * J u) := by
              have := hcomm_M s; simp only [hs, ↓reduceIte, neg_smul, one_smul] at this
              rw [this]; simp only [mul_neg, neg_mul]
          _ = -((J s * J s) * (J r * J t) * J u) := by simp only [mul_assoc]
          _ = (J r * J t) * J u := by rw [hJ2 s]; simp only [neg_mul, one_mul, neg_neg]
      · simp only [hs, ↓reduceIte, one_smul]
        calc J s * (J r * J t) * (J s * J u) = J s * ((J r * J t) * J s) * J u := by simp only [mul_assoc]
          _ = J s * (J s * (J r * J t)) * J u := by
              have := hcomm_M s; simp only [hs, ↓reduceIte, one_smul] at this; rw [this]
          _ = (J s * J s) * (J r * J t) * J u := by simp only [mul_assoc]
          _ = -((J r * J t) * J u) := by rw [hJ2 s]; simp only [neg_mul, one_mul]
    rw [ht1, ht2, smul_sub, sub_eq_add_neg]
  have htrK_zero : s ≠ r ∧ s ≠ t ∨ (u ≠ r ∧ u ≠ t) →
      Matrix.trace ((J s * J u).transpose * (J r * J t)) = 0 := by
    intro hc
    have hsort : ∀ a b : Fin 7, a ≠ b →
        ∃ (p q : Fin 7) (sg : ℝ), p < q ∧ (p = a ∧ q = b ∨ p = b ∧ q = a) ∧
          J a * J b = sg • (J p * J q) := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, 1, hlt, Or.inl ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨b, a, -1, hgt, Or.inr ⟨rfl, rfl⟩, by rw [hJ3 a b hab]; simp⟩
    obtain ⟨p1, q1, sg1, hlt1, hpq1, heq1⟩ := hsort s u hsu
    obtain ⟨p2, q2, sg2, hlt2, hpq2, heq2⟩ := hsort r t hrt
    have hne : (p1, q1) ≠ (p2, q2) := by
      intro e
      have hp : p1 = p2 := congrArg Prod.fst e
      have hq : q1 = q2 := congrArg Prod.snd e
      rcases hc with ⟨hsr, hst⟩ | ⟨hur, hut⟩ <;>
        rcases hpq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hpq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp_all
    rw [heq1, heq2, Matrix.transpose_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Matrix.trace_smul, Matrix.trace_smul, trace_prod4_zero hJ1 hJ2 hJ3 hlt1 hlt2 hne]
    simp
  rw [htrJ, mul_zero, zero_mul, sub_zero, hprod]
  by_cases hur : u = r
  · subst hur
    have hc : J u * (J u * J t) - (J u * J t) * J u = -(2 : ℝ) • J t := by
      have := comm_J_JJ hJ2 hJ3 u u t hrt; simpa only [↓reduceIte] using this
    rw [hc]
    by_cases hst : s = t
    · subst hst
      have htrK : Matrix.trace ((J s * J u).transpose * (J u * J s)) = -8 := by
        rw [hJ3 s u hsu, Matrix.transpose_neg, neg_mul, Matrix.trace_neg,
          trace_mul_skew_self hMsk hMsq]
      rw [htrK]; simp only [or_true, ↓reduceIte, neg_smul, one_smul, smul_neg, neg_neg,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have htrK := htrK_zero (Or.inl ⟨hsu, hst⟩)
      rw [htrK]; simp only [hsu, hst, or_self, ↓reduceIte, one_smul, smul_neg,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · by_cases hut : u = t
    · subst hut
      have hc : J u * (J r * J u) - (J r * J u) * J u = (2 : ℝ) • J r := by
        have := comm_J_JJ hJ2 hJ3 u r u hrt; simpa only [hrt.symm, ↓reduceIte] using this
      rw [hc]
      by_cases hsr : s = r
      · subst hsr
        have htrK : Matrix.trace ((J s * J u).transpose * (J s * J u)) = 8 :=
          trace_mul_skew_self hMsk hMsq
        rw [htrK]; simp only [hur, true_or, ↓reduceIte, neg_smul, one_smul,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
      · have htrK := htrK_zero (Or.inl ⟨hsr, hsu⟩)
        rw [htrK]; simp only [hur, hsr, hsu, or_self, ↓reduceIte, one_smul,
          Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hc : J u * (J r * J t) - (J r * J t) * J u = 0 := by
        have := comm_J_JJ hJ2 hJ3 u r t hrt; simpa only [hur, hut, ↓reduceIte] using this
      have htrK := htrK_zero (Or.inr ⟨hur, hut⟩)
      rw [hc, htrK]; simp [hur, hut]

private lemma contract_Dterm_J_rt {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (r t u v : Fin 7) (hrt : r ≠ t) (huv : u ≠ v) (i j : Fin 8) :
    (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J u) (J v) i j k l * (J r * J t) k l) =
      if u = r ∧ v ≠ t then -4 * (J t * J v) i j
      else if u = t ∧ v ≠ r then 4 * (J r * J v) i j
      else if v = r ∧ u ≠ t then -4 * (J t * J u) i j
      else if v = t ∧ u ≠ r then 4 * (J r * J u) i j
      else 0 := by
  have hMsk : (J r * J t).transpose = -(J r * J t) := by
    rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 t r hrt.symm]
  rw [contract_Dterm (hJ1 u) (hJ1 v) hMsk i j]
  have htr1 : Matrix.trace ((J v).transpose * (J r * J t)) = 0 := by
    rw [hJ1 v, neg_mul, Matrix.trace_neg, trace_prod3_zero hJ1 hJ2 hJ3 v r t hrt, neg_zero]
  have htr2 : Matrix.trace ((J u).transpose * (J r * J t)) = 0 := by
    rw [hJ1 u, neg_mul, Matrix.trace_neg, trace_prod3_zero hJ1 hJ2 hJ3 u r t hrt, neg_zero]
  rw [htr1, htr2]
  have hpair_r : ∀ x : Fin 7, x ≠ r → x ≠ t →
      J r * (J r * J t) * J x + J x * (J r * J t) * J r = -(2 : ℝ) • (J t * J x) := by
    intro x hxr hxt
    have h1 : J r * (J r * J t) * J x = -(J t * J x) := by
      rw [← mul_assoc (J r) (J r) (J t), hJ2 r, neg_mul, one_mul, neg_mul]
    have h2 : J x * (J r * J t) * J r = -(J t * J x) := by
      calc J x * (J r * J t) * J r = J x * (J r * (J t * J r)) := by simp only [mul_assoc]
        _ = -(J x * (J r * J r) * J t) := by rw [hJ3 t r hrt.symm]; simp only [mul_neg, mul_assoc]
        _ = J x * J t := by rw [hJ2 r]; simp only [mul_neg, neg_mul, mul_one, neg_neg]
        _ = -(J t * J x) := hJ3 x t hxt
    rw [h1, h2]; ext a b; simp; ring
  have hpair_t : ∀ x : Fin 7, x ≠ r → x ≠ t →
      J t * (J r * J t) * J x + J x * (J r * J t) * J t = (2 : ℝ) • (J r * J x) := by
    intro x hxr hxt
    have h1 : J t * (J r * J t) * J x = J r * J x := by
      have : J t * (J r * J t) = J r := by
        rw [← mul_assoc, hJ3 t r hrt.symm, neg_mul, mul_assoc, hJ2 t, mul_neg, mul_one, neg_neg]
      rw [this]
    have h2 : J x * (J r * J t) * J t = J r * J x := by
      calc J x * (J r * J t) * J t = J x * (J r * (J t * J t)) := by simp only [mul_assoc]
        _ = -(J x * J r) := by rw [hJ2 t]; simp only [mul_neg, mul_one]
        _ = J r * J x := by rw [hJ3 x r hxr, neg_neg]
    rw [h1, h2]; ext a b; simp; ring
  have hrt_zero : J r * (J r * J t) * J t + J t * (J r * J t) * J r = 0 := by
    have h1 : J r * (J r * J t) * J t = 1 := by
      rw [← mul_assoc (J r) (J r) (J t), hJ2 r, neg_mul, one_mul, neg_mul, hJ2 t, neg_neg]
    have h2 : J t * (J r * J t) * J r = -1 := by
      have : J t * (J r * J t) = J r := by
        rw [← mul_assoc, hJ3 t r hrt.symm, neg_mul, mul_assoc, hJ2 t, mul_neg, mul_one, neg_neg]
      rw [this, hJ2 r]
    rw [h1, h2, add_neg_cancel]
  by_cases hur : u = r
  · subst hur
    by_cases hvt : v = t
    · subst hvt
      simp only [hrt, hrt.symm, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte,
        hrt_zero, Matrix.zero_apply, mul_zero, zero_mul, sub_zero]
    · have hp := hpair_r v huv.symm hvt
      rw [hp]
      simp only [true_and, hvt, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul,
        sub_zero, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · by_cases hut : u = t
    · subst hut
      by_cases hvr : v = r
      · subst hvr
        rw [add_comm, hrt_zero]
        simp only [hrt, hrt.symm, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte,
          Matrix.zero_apply, mul_zero, zero_mul, sub_zero]
      · have hp := hpair_t v hvr huv.symm
        rw [hp]
        simp only [hur, false_and, ↓reduceIte, true_and, hvr, ne_eq, not_false_eq_true, mul_zero,
          zero_mul, sub_zero, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · by_cases hvr : v = r
      · subst hvr
        have hp := hpair_r u huv hut
        rw [add_comm (J u * (J v * J t) * J v), hp]
        simp only [hur, hut, false_and, ↓reduceIte, true_and, ne_eq, not_false_eq_true, mul_zero,
          zero_mul, sub_zero, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]; ring
      · by_cases hvt : v = t
        · subst hvt
          have hp := hpair_t u hur huv
          rw [add_comm (J u * (J r * J v) * J v), hp]
          simp only [hur, hut, hvr, false_and, ↓reduceIte, true_and, ne_eq, not_false_eq_true,
            mul_zero, zero_mul, sub_zero, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
        · have hcomm : (J r * J t) * J v = J v * (J r * J t) := by
            calc (J r * J t) * J v = J r * (J t * J v) := by rw [mul_assoc]
              _ = -(J r * (J v * J t)) := by rw [hJ3 t v (Ne.symm hvt)]; simp only [mul_neg]
              _ = J v * (J r * J t) := by
                  rw [← mul_assoc, hJ3 r v (Ne.symm hvr)]; simp only [neg_mul, neg_neg, mul_assoc]
          have hcomm_u : J u * (J r * J t) = (J r * J t) * J u := by
            calc J u * (J r * J t) = (J u * J r) * J t := by rw [mul_assoc]
              _ = -(J r * (J u * J t)) := by rw [hJ3 u r hur]; simp only [neg_mul, mul_assoc]
              _ = (J r * J t) * J u := by rw [hJ3 u t hut]; simp only [mul_neg, neg_neg, mul_assoc]
          have h0 : J u * (J r * J t) * J v + J v * (J r * J t) * J u = 0 := by
            calc J u * (J r * J t) * J v + J v * (J r * J t) * J u
                = (J r * J t) * (J u * J v) + (J r * J t) * (J v * J u) := by
                    rw [hcomm_u, ← hcomm]; simp only [mul_assoc]
              _ = (J r * J t) * (J u * J v + J v * J u) := by rw [← mul_add]
              _ = 0 := by rw [hJ3 u v huv, neg_add_cancel, mul_zero]
          rw [h0]
          simp [hur, hut, hvr, hvt]

private lemma trace_cyc_term {M N : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M.transpose = -M) (hN : N.transpose = -N) (v : Fin 8 → ℝ) (q : Fin 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, (v q * M i j + v i * M j q + v j * M q i) * N i j) =
      Matrix.trace (M.transpose * N) * v q + 2 * ((M * N) *ᵥ v) q := by
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, v q * M i j * N i j) =
      Matrix.trace (M.transpose * N) * v q := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : (∑ i : Fin 8, ∑ j : Fin 8, v j * M q i * N i j) = ((M * N) *ᵥ v) q := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, v i * M j q * N i j) = ((M * N) *ᵥ v) q := by
    rw [← h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [skew_entry' hM j q, skew_entry' hN i j]; ring
  simp only [add_mul, Finset.sum_add_distrib, h1, h2, h3]; ring

private lemma solve_seven {w4 : Fin 4 → Fin 4 → ℝ}
    {c : Fin 7 → ℝ} {J : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    {A : Fin 8 → Matrix (Fin 8) (Fin 8) ℝ}
    {D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ}
    (hw4 : ∀ a b, w4 a ⬝ᵥ w4 b = if a = b then 1 else 0)
    (h012 : ∀ s : Fin 3, J ⟨s.val, by omega⟩ = M ⟨s.val, by omega⟩)
    (h3456 : ∀ a : Fin 4, J ⟨a.val + 3, by omega⟩ = ∑ b : Fin 4, w4 a b • M ⟨b.val + 3, by omega⟩)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l = ∑ s : Fin 7, c s * Dterm (J s * A q - A q * J s) (J s) i j k l)
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ q i j k l, D q i j k l = 0 := by
  let cbar : ℝ := (∑ s : Fin 7, c s) / 7
  let d : Fin 7 → ℝ := fun s => c s - cbar
  have hd_sum : ∑ s : Fin 7, d s = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cbar]
    ring
  have hD_d : ∀ q i j k l,
      D q i j k l = ∑ s : Fin 7, d s * Dterm (J s * A q - A q * J s) (J s) i j k l := by
    intro q i j k l
    rw [hD]
    have h0 := sum_Dterm_comm_zero hw4 h012 h3456 (hA q) i j k l
    simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  by_cases hnc : ∃ r t : Fin 7, d r ≠ d t
  · -- Expand each A q in the 28-element basis
    let a : Fin 7 → Fin 8 → ℝ := fun t q => Matrix.trace ((A q).transpose * J t) / 8
    let b : Fin 7 → Fin 7 → Fin 8 → ℝ := fun u v q =>
      Matrix.trace ((A q).transpose * (J u * J v)) / 8
    have hb_skew : ∀ u v : Fin 7, u ≠ v → b v u = -b u v := by
      intro u v huv; ext q; simp only [b, Pi.neg_apply, hJ3 v u huv.symm, mul_neg,
        Matrix.trace_neg]; ring
    have hD_exp : ∀ q i j k l,
        D q i j k l =
          (2 * ∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t, d s * Dterm (J s * J t) (J s) i j k l) +
          (2 * ∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
            Dterm (J p.val.1) (J p.val.2) i j k l) := by
      intro q i j k l
      rw [hD_d]
      have hAq := skew_expand_28 hJ1 hJ2 hJ3 (hA q)
      have hcomm_s : ∀ s : Fin 7,
          J s * A q - A q * J s =
            (∑ t : Fin 7, (if s = t then 0 else (2 * a t q) • (J s * J t))) +
            (∑ p : Pairs7,
              (if s = p.val.1 then -(2 * b p.val.1 p.val.2 q) • J p.val.2
               else if s = p.val.2 then (2 * b p.val.1 p.val.2 q) • J p.val.1
               else 0)) := by
        intro s
        conv_lhs => rw [hAq]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
          add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, comm_J_J hJ3 s t]
          by_cases hst : s = t <;> simp [hst, smul_smul, mul_comm, a]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
            comm_J_JJ hJ2 hJ3 s p.val.1 p.val.2 (ne_of_lt p.property)]
          by_cases h1 : s = p.val.1
          · simp [h1, smul_smul, mul_comm, b]
          · by_cases h2 : s = p.val.2 <;> simp [h1, h2, smul_smul, mul_comm, b]
      have hterm : ∀ s : Fin 7,
          d s * Dterm (J s * A q - A q * J s) (J s) i j k l =
            (∑ t : Fin 7, if s = t then 0 else 2 * d s * a t q * Dterm (J s * J t) (J s) i j k l) +
            (∑ p : Pairs7,
              if s = p.val.1 then -(2 * d s * b p.val.1 p.val.2 q) * Dterm (J p.val.2) (J p.val.1) i j k l
              else if s = p.val.2 then (2 * d s * b p.val.1 p.val.2 q) * Dterm (J p.val.1) (J p.val.2) i j k l
              else 0) := by
        intro s
        rw [hcomm_s s, Dterm_add_left, Dterm_sum_left, Dterm_sum_left, mul_add,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hst : s = t <;> simp [hst, Dterm, mul_add, mul_sub]; ring
        · refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : s = p.val.1
          · subst h1; simp only [↓reduceIte, Dterm, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
          · by_cases h2 : s = p.val.2
            · subst h2; simp only [h1, ↓reduceIte, Dterm, Matrix.smul_apply, smul_eq_mul]; ring
            · simp [h1, h2, Dterm]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        have : ∀ s : Fin 7, (if s = t then 0 else 2 * d s * a t q * Dterm (J s * J t) (J s) i j k l) =
            if s ∈ Finset.univ.erase t then 2 * (a t q * (d s * Dterm (J s * J t) (J s) i j k l)) else 0 := by
          intro s; by_cases hst : s = t <;> simp [hst, Finset.mem_erase]; ring
        simp_rw [this]; rw [Finset.sum_ite_mem, Finset.univ_inter]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsum_p : (∑ s : Fin 7,
            if s = p.val.1 then -(2 * d s * b p.val.1 p.val.2 q) * Dterm (J p.val.2) (J p.val.1) i j k l
            else if s = p.val.2 then (2 * d s * b p.val.1 p.val.2 q) * Dterm (J p.val.1) (J p.val.2) i j k l
            else 0) =
            -(2 * d p.val.1 * b p.val.1 p.val.2 q) * Dterm (J p.val.2) (J p.val.1) i j k l +
            (2 * d p.val.2 * b p.val.1 p.val.2 q) * Dterm (J p.val.1) (J p.val.2) i j k l := by
          have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.val.1)]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single p.val.2]
          · simp [hne.symm]
          · intro s hs hsp2
            simp [Finset.ne_of_mem_erase hs, hsp2]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) h
        rw [hsum_p, Dterm_symm (J p.val.2) (J p.val.1)]; ring
    -- Contract D_q with J_r on (k, l)
    let y : Fin 7 → Fin 7 → Fin 8 → ℝ := fun r t q => 40 * (d r - d t) * b r t q
    let z : Fin 7 → Fin 7 → Fin 8 → ℝ := fun r t q => -(8 * (6 * d r + d t)) * a t q
    have hCr : ∀ (r : Fin 7) (q i j : Fin 8),
        (∑ k : Fin 8, ∑ l : Fin 8, D q i j k l * J r k l) =
          ∑ t ∈ Finset.univ.erase r, (y r t q * J t i j + z r t q * (J r * J t) i j) := by
      intro r q i j
      simp_rw [hD_exp, add_mul, Finset.sum_add_distrib]
      have hterm1 : (∑ k : Fin 8, ∑ l : Fin 8,
          2 * (∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t,
            d s * Dterm (J s * J t) (J s) i j k l) * J r k l) =
          ∑ t ∈ Finset.univ.erase r, z r t q * (J r * J t) i j := by
        have hswap : (∑ k : Fin 8, ∑ l : Fin 8,
            2 * (∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t,
              d s * Dterm (J s * J t) (J s) i j k l) * J r k l) =
            2 * ∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t,
              d s * (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J t) (J s) i j k l * J r k l) := by
          calc (∑ k : Fin 8, ∑ l : Fin 8,
                2 * (∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t,
                  d s * Dterm (J s * J t) (J s) i j k l) * J r k l)
              = ∑ k : Fin 8, ∑ l : Fin 8, ∑ t : Fin 7, ∑ s ∈ Finset.univ.erase t,
                  2 * (a t q * (d s * (Dterm (J s * J t) (J s) i j k l * J r k l))) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun s _ => by ring
            _ = ∑ k : Fin 8, ∑ t : Fin 7, ∑ l : Fin 8, ∑ s ∈ Finset.univ.erase t,
                  2 * (a t q * (d s * (Dterm (J s * J t) (J s) i j k l * J r k l))) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ t : Fin 7, ∑ k : Fin 8, ∑ l : Fin 8, ∑ s ∈ Finset.univ.erase t,
                  2 * (a t q * (d s * (Dterm (J s * J t) (J s) i j k l * J r k l))) :=
                Finset.sum_comm
            _ = ∑ t : Fin 7, ∑ k : Fin 8, ∑ s ∈ Finset.univ.erase t, ∑ l : Fin 8,
                  2 * (a t q * (d s * (Dterm (J s * J t) (J s) i j k l * J r k l))) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ t : Fin 7, ∑ s ∈ Finset.univ.erase t, ∑ k : Fin 8, ∑ l : Fin 8,
                  2 * (a t q * (d s * (Dterm (J s * J t) (J s) i j k l * J r k l))) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_comm
            _ = 2 * ∑ t : Fin 7, a t q * ∑ s ∈ Finset.univ.erase t,
                  d s * (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J t) (J s) i j k l * J r k l) := by
                simp_rw [Finset.mul_sum]
        rw [hswap]
        have hinner : ∀ t : Fin 7,
            (∑ s ∈ Finset.univ.erase t, d s * (∑ k : Fin 8, ∑ l : Fin 8,
              Dterm (J s * J t) (J s) i j k l * J r k l)) =
            if t = r then 0 else -(4 * (6 * d r + d t)) * (J r * J t) i j := by
          intro t
          by_cases htr : t = r
          · subst htr
            simp only [↓reduceIte]
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [contract_Dterm_JJ_r hJ1 hJ2 hJ3 t s t (Finset.ne_of_mem_erase hs) i j]
            simp [Finset.ne_of_mem_erase hs |>.symm]
          · simp only [htr, ↓reduceIte]
            have hcon : ∀ s ∈ Finset.univ.erase t,
                d s * (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J t) (J s) i j k l * J r k l) =
                (4 * d s - if s = r then 24 * d r else 0) * (J r * J t) i j := by
              intro s hs
              rw [contract_Dterm_JJ_r hJ1 hJ2 hJ3 r s t (Finset.ne_of_mem_erase hs) i j]
              by_cases hsr : s = r
              · subst hsr; simp; ring
              · simp [hsr, Ne.symm hsr, Ne.symm htr]; ring
            rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul, Finset.sum_sub_distrib]
            have hds : ∑ s ∈ Finset.univ.erase t, d s = -d t := by
              have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ t)
              rw [hd_sum] at this; linarith
            rw [← Finset.mul_sum, hds]
            simp [Finset.mem_erase, htr, Ne.symm htr]; ring
        simp_rw [hinner]
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.ne_of_mem_erase ht, ↓reduceIte, z]; ring
      have hterm2 : (∑ k : Fin 8, ∑ l : Fin 8,
          2 * (∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
            Dterm (J p.val.1) (J p.val.2) i j k l) * J r k l) =
          ∑ t ∈ Finset.univ.erase r, y r t q * J t i j := by
        have hswap : (∑ k : Fin 8, ∑ l : Fin 8,
            2 * (∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
              Dterm (J p.val.1) (J p.val.2) i j k l) * J r k l) =
            2 * ∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
              (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J p.val.1) (J p.val.2) i j k l * J r k l) := by
          calc (∑ k : Fin 8, ∑ l : Fin 8,
                2 * (∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                  Dterm (J p.val.1) (J p.val.2) i j k l) * J r k l)
              = ∑ k : Fin 8, ∑ l : Fin 8, ∑ p : Pairs7,
                  2 * ((d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                    (Dterm (J p.val.1) (J p.val.2) i j k l * J r k l)) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ k : Fin 8, ∑ p : Pairs7, ∑ l : Fin 8,
                  2 * ((d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                    (Dterm (J p.val.1) (J p.val.2) i j k l * J r k l)) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ p : Pairs7, ∑ k : Fin 8, ∑ l : Fin 8,
                  2 * ((d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                    (Dterm (J p.val.1) (J p.val.2) i j k l * J r k l)) :=
                Finset.sum_comm
            _ = 2 * ∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                  (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J p.val.1) (J p.val.2) i j k l * J r k l) := by
                simp_rw [Finset.mul_sum]
        rw [hswap]
        have hp_val : ∀ p : Pairs7,
            2 * ((d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
              (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J p.val.1) (J p.val.2) i j k l * J r k l)) =
            (if r = p.val.1 then y r p.val.2 q * J p.val.2 i j else 0) +
            (if r = p.val.2 then y r p.val.1 q * J p.val.1 i j else 0) := by
          intro p
          rw [contract_Dterm_J_r hJ1 hJ2 hJ3 r p.val.1 p.val.2 (ne_of_lt p.property) i j]
          by_cases h1 : r = p.val.1
          · have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
            rw [h1]; simp only [hne, ↓reduceIte, y]; ring
          · by_cases h2 : r = p.val.2
            · have hsk : b p.val.1 r q = -b r p.val.1 q := by
                have := congrFun (hb_skew r p.val.1 (by rw [h2]; exact ne_of_gt p.property)) q
                simp only [Pi.neg_apply] at this; exact this
              rw [h2] at h1 ⊢
              simp only [h1, ↓reduceIte, y]
              rw [← h2, hsk]
              ring
            · simp [h1, h2]
        rw [Finset.mul_sum]; simp_rw [hp_val]; rw [Finset.sum_add_distrib]
        have hs1 : (∑ p : Pairs7, if r = p.val.1 then y r p.val.2 q * J p.val.2 i j else 0) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin 7 => r < t), y r t q * J t i j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ => p.val.2) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp ▸ p.property
          · intro p1 hp1 p2 hp2 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Subtype.ext (Prod.ext (by rw [← hp1, ← hp2]) h2)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact ⟨⟨(r, t), ht⟩, by simp, rfl⟩
          · intro p hp; rfl
        have hs2 : (∑ p : Pairs7, if r = p.val.2 then y r p.val.1 q * J p.val.1 i j else 0) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin 7 => t < r), y r t q * J t i j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ => p.val.1) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp ▸ p.property
          · intro p1 hp1 p2 hp2 h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Subtype.ext (Prod.ext h1 (by rw [← hp1, ← hp2]))
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact ⟨⟨(t, r), ht⟩, by simp, rfl⟩
          · intro p hp; rfl
        rw [hs1, hs2, ← Finset.sum_union (Finset.disjoint_filter.mpr fun t _ h1 h2 =>
          not_lt_of_gt h1 h2)]
        congr 1; ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_iff_lt_or_gt, or_comm, and_true]
      rw [hterm1, hterm2, add_comm]
    -- Apply sub_trace_eq for each r : Fin 7
    have hsub : ∀ r : Fin 7,
        (∀ t : Fin 7, t ≠ r → J t *ᵥ y r t + (J r * J t) *ᵥ z r t = 0) ∧
        (∑ t ∈ Finset.univ.erase r, (J r * J t) *ᵥ z r t = 0) := fun r =>
      sub_trace_eq hJ1 hJ2 hJ3 r (y r) (z r) fun q i j => by
        simp_rw [← hCr r]
        have h : (∑ k : Fin 8, ∑ l : Fin 8, (D q i j k l + D i j q k l + D j q i k l) * J r k l) = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            rw [hB q i j k l, zero_mul]
        simp only [add_mul, Finset.sum_add_distrib] at h
        linarith
    -- Define w t = J t *ᵥ a t and derive the 3 scalar equations
    let w : Fin 7 → Fin 8 → ℝ := fun t => J t *ᵥ a t
    have ha_from_w : ∀ t : Fin 7, a t = -(J t *ᵥ w t) := fun t => by
      simp only [w, Matrix.mulVec_mulVec, hJ2 t, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
    have hrel : ∀ r t : Fin 7, r ≠ t →
        (5 * (d r - d t)) • b r t = (6 * d r + d t) • ((J r * J t) *ᵥ w t) := by
      intro r t hrt
      have h := (hsub r).1 t hrt.symm
      have hj := congrArg (J t *ᵥ ·) h
      simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hJ2 t, Matrix.neg_mulVec, Matrix.one_mulVec, y, z] at hj
      have hjrt : J t * (J r * J t) = J r := by
        rw [← mul_assoc, hJ3 t r hrt.symm, neg_mul, mul_assoc, hJ2 t, mul_neg, mul_one, neg_neg]
      have h1 : -y r t + J r *ᵥ z r t = 0 := by
        calc -y r t + J r *ᵥ z r t
            = -(y r t) + (J t * (J r * J t)) *ᵥ z r t := by rw [hjrt]
          _ = 0 := by simpa only [y, z] using hj
      have h2 : (40 * (d r - d t)) • b r t = (8 * (6 * d r + d t)) • (-(J r *ᵥ a t)) := by
        ext q
        have hq := congrFun h1 q
        have hzr : (J r *ᵥ z r t) q = -(8 * (6 * d r + d t)) * (J r *ᵥ a t) q := by
          change (J r *ᵥ ((-(8 * (6 * d r + d t))) • a t)) q = _
          rw [Matrix.mulVec_smul]; rfl
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, hzr, y] at hq
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; linarith
      rw [ha_from_w t, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec] at h2
      ext q
      have hq := congrFun h2 q
      simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢; linarith
    have hpair_w : ∀ r t : Fin 7, r ≠ t →
        (6 * d r + d t) • w t + (6 * d t + d r) • w r = 0 := by
      intro r t hrt
      have h1 := hrel r t hrt
      have h2 := hrel t r hrt.symm
      rw [hb_skew r t hrt] at h2
      have h3 : (6 * d r + d t) • ((J r * J t) *ᵥ w t) +
          (6 * d t + d r) • ((J r * J t) *ᵥ w r) = 0 := by
        rw [hJ3 t r hrt.symm, Matrix.neg_mulVec, smul_neg] at h2
        ext q
        have hq1 := congrFun h1 q
        have hq2 := congrFun h2 q
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
          smul_eq_mul] at hq1 hq2 ⊢
        linarith
      have hsq : (J r * J t) * (J r * J t) = -1 := by
        calc (J r * J t) * (J r * J t) = J r * (J t * J r) * J t := by simp only [mul_assoc]
          _ = -(J r * J r) * (J t * J t) := by rw [hJ3 t r hrt.symm]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -1 := by rw [hJ2 r, hJ2 t]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
      have h4 := congrArg ((J r * J t) *ᵥ ·) h3
      simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg] at h4
      ext q; have hq := congrFun h4 q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hq ⊢
      linarith
    have heq_w : ∀ r t : Fin 7, r ≠ t → d r = d t → d r • w t = 0 := by
      intro r t hrt hdeq
      have h1 := hrel r t hrt
      rw [hdeq, sub_self, mul_zero, zero_smul] at h1
      have hsq : (J r * J t) * (J r * J t) = -1 := by
        calc (J r * J t) * (J r * J t) = J r * (J t * J r) * J t := by simp only [mul_assoc]
          _ = -(J r * J r) * (J t * J t) := by rw [hJ3 t r hrt.symm]; simp only [mul_neg, neg_mul, mul_assoc]
          _ = -1 := by rw [hJ2 r, hJ2 t]; simp only [neg_mul, mul_neg, one_mul, neg_neg]
      have h2 := congrArg ((J r * J t) *ᵥ ·) h1.symm
      simp only [Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsq,
        Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, neg_eq_zero] at h2
      ext q
      have hq := congrFun h2 q
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq ⊢; rw [hdeq]; linarith
    have hsum_w : ∀ r : Fin 7,
        (7 * d r) • w r = (6 * d r) • (∑ t : Fin 7, w t) + ∑ t : Fin 7, d t • w t := by
      intro r
      have h := congrArg (J r *ᵥ ·) (hsub r).2
      simp only [Matrix.mulVec_zero, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
        ← mul_assoc, hJ2 r, neg_mul, one_mul, Matrix.neg_mulVec] at h
      have h8 : (∑ t ∈ Finset.univ.erase r, (6 * d r + d t) • w t) = 0 := by
        ext q
        have hq := congrFun h q
        have hterm : ∀ t ∈ Finset.univ.erase r,
            (-(J t *ᵥ z r t)) q = 8 * (6 * d r + d t) * w t q := fun t _ => by
          change (-(J t *ᵥ ((-(8 * (6 * d r + d t))) • a t))) q = _
          rw [Matrix.mulVec_smul]; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, w]; ring
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq ⊢
        rw [Finset.sum_congr rfl hterm] at hq
        simp_rw [mul_assoc] at hq
        rw [← Finset.mul_sum] at hq
        linarith
      have hfull := Finset.add_sum_erase Finset.univ (fun t => (6 * d r + d t) • w t) (Finset.mem_univ r)
      rw [h8, add_zero] at hfull
      have hexp : (∑ t : Fin 7, (6 * d r + d t) • w t) =
          (6 * d r) • (∑ t : Fin 7, w t) + ∑ t : Fin 7, d t • w t := by
        simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [hexp] at hfull
      ext q
      have hq := congrFun hfull q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢; linarith
    -- Handle the 5+1+1 symmetric case directly via C_{r0, t0} traced against J r0
    by_cases h511 : ∃ r0 t0 : Fin 7, r0 ≠ t0 ∧ d r0 ≠ 0 ∧ d t0 = -d r0 ∧
        ∀ s : Fin 7, s ≠ r0 → s ≠ t0 → d s = 0
    · obtain ⟨r0, t0, hrt, hdr0, hdt0, hdz⟩ := h511
      let rest : Finset (Fin 7) := (Finset.univ.erase r0).erase t0
      have hrest_card : rest.card = 5 := by
        have ht0m : t0 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ _⟩
        have h1 : (Finset.univ.erase r0).card = 6 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
        rw [Finset.card_erase_of_mem ht0m, h1]
      have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s0, hs0⟩ := hrest_ne
      have hs0_t : s0 ≠ t0 := (Finset.mem_erase.mp hs0).1
      have hs0_r : s0 ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs0).2).1
      have hT0 : ∑ t : Fin 7, d t • w t = 0 := by
        have h := hsum_w s0; rw [hdz s0 hs0_r hs0_t] at h; simpa using h.symm
      let S : Fin 8 → ℝ := ∑ t : Fin 7, w t
      let u : Fin 8 → ℝ := (-(1 / 7 : ℝ)) • S
      have hw_r0 : w r0 = (-6 : ℝ) • u := by
        have h := hsum_w r0; rw [hT0, add_zero] at h
        ext q; have hq := congrFun h q
        simp only [Pi.smul_apply, smul_eq_mul, u] at hq ⊢
        have hc : d r0 * (7 * w r0 q - 6 * S q) = 0 := by linarith
        linarith [(mul_eq_zero.mp hc).resolve_left hdr0]
      have hw_t0 : w t0 = (-6 : ℝ) • u := by
        have h := hsum_w t0; rw [hT0, add_zero, hdt0] at h
        ext q; have hq := congrFun h q
        simp only [Pi.smul_apply, smul_eq_mul, u] at hq ⊢
        have hc : d r0 * (7 * w t0 q - 6 * S q) = 0 := by linarith
        linarith [(mul_eq_zero.mp hc).resolve_left hdr0]
      have hw_rest : ∀ s ∈ rest, w s = u := by
        intro s hs
        have hst : s ≠ t0 := (Finset.mem_erase.mp hs).1
        have hsr : s ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hp := hpair_w s r0 hsr
        rw [hdz s hsr hst, hw_r0] at hp
        ext q; have hq := congrFun hp q
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hq ⊢
        have hc : d r0 * (w s q - u q) = 0 := by linarith
        linarith [(mul_eq_zero.mp hc).resolve_left hdr0]
      have ha_r0 : a r0 = (6 : ℝ) • (J r0 *ᵥ u) := by
        rw [ha_from_w r0, hw_r0, Matrix.mulVec_smul]; ext q; simp
      have ha_t0 : a t0 = (6 : ℝ) • (J t0 *ᵥ u) := by
        rw [ha_from_w t0, hw_t0, Matrix.mulVec_smul]; ext q; simp
      have hb_r0 : ∀ s ∈ rest, b r0 s = (6 / 5 : ℝ) • ((J r0 * J s) *ᵥ u) := by
        intro s hs
        have hst : s ≠ t0 := (Finset.mem_erase.mp hs).1
        have hsr : s ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hr := hrel r0 s hsr.symm
        rw [hdz s hsr hst, hw_rest s hs] at hr
        ext q; have hq := congrFun hr q
        simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢
        have hc : d r0 * (5 * b r0 s q - 6 * ((J r0 * J s) *ᵥ u) q) = 0 := by linarith
        linarith [(mul_eq_zero.mp hc).resolve_left hdr0]
      have hb_t0 : ∀ s ∈ rest, b t0 s = (6 / 5 : ℝ) • ((J t0 * J s) *ᵥ u) := by
        intro s hs
        have hst : s ≠ t0 := (Finset.mem_erase.mp hs).1
        have hsr : s ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hr := hrel t0 s hst.symm
        rw [hdz s hsr hst, hdt0, hw_rest s hs] at hr
        ext q; have hq := congrFun hr q
        simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢
        have hc : d r0 * (5 * b t0 s q - 6 * ((J t0 * J s) *ᵥ u) q) = 0 := by linarith
        linarith [(mul_eq_zero.mp hc).resolve_left hdr0]
      -- Contract D with J r0 * J t0
      let C : Fin 8 → Fin 8 → Fin 8 → ℝ := fun q i j =>
        ∑ k : Fin 8, ∑ l : Fin 8, D q i j k l * (J r0 * J t0) k l
      have hC_eq : ∀ q i j : Fin 8, C q i j =
          (-240 * d r0) * (J t0 *ᵥ u) q * J r0 i j +
          (-240 * d r0) * (J r0 *ᵥ u) q * J t0 i j +
          ∑ s ∈ rest,
            ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) q * (J t0 * J s) i j +
             (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) q * (J r0 * J s) i j) := by
        intro q i j
        simp only [C, hD_exp, add_mul, Finset.sum_add_distrib]
        have hT1 : (∑ k : Fin 8, ∑ l : Fin 8,
            2 * (∑ v : Fin 7, a v q * ∑ s ∈ Finset.univ.erase v,
              d s * Dterm (J s * J v) (J s) i j k l) * (J r0 * J t0) k l) =
            (-240 * d r0) * (J t0 *ᵥ u) q * J r0 i j +
            (-240 * d r0) * (J r0 *ᵥ u) q * J t0 i j := by
          have hsw : (∑ k : Fin 8, ∑ l : Fin 8,
              2 * (∑ v : Fin 7, a v q * ∑ s ∈ Finset.univ.erase v,
                d s * Dterm (J s * J v) (J s) i j k l) * (J r0 * J t0) k l) =
              2 * ∑ v : Fin 7, a v q * ∑ s ∈ Finset.univ.erase v,
                d s * (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J v) (J s) i j k l * (J r0 * J t0) k l) := by
            let F : Fin 7 → Fin 7 → Fin 8 → Fin 8 → ℝ := fun v s k l =>
              2 * (a v q * (d s * (Dterm (J s * J v) (J s) i j k l * (J r0 * J t0) k l)))
            have hL : (∑ k : Fin 8, ∑ l : Fin 8,
                2 * (∑ v : Fin 7, a v q * ∑ s ∈ Finset.univ.erase v,
                  d s * Dterm (J s * J v) (J s) i j k l) * (J r0 * J t0) k l) =
                ∑ k : Fin 8, ∑ l : Fin 8, ∑ v : Fin 7, ∑ s ∈ Finset.univ.erase v, F v s k l :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ => by simp only [F]; ring
            have hR : 2 * (∑ v : Fin 7, a v q * ∑ s ∈ Finset.univ.erase v,
                d s * (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J s * J v) (J s) i j k l * (J r0 * J t0) k l)) =
                ∑ v : Fin 7, ∑ s ∈ Finset.univ.erase v, ∑ k : Fin 8, ∑ l : Fin 8, F v s k l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            rw [hL, hR]
            calc (∑ k : Fin 8, ∑ l : Fin 8, ∑ v : Fin 7, ∑ s ∈ Finset.univ.erase v, F v s k l)
                = ∑ k : Fin 8, ∑ v : Fin 7, ∑ l : Fin 8, ∑ s ∈ Finset.univ.erase v, F v s k l :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ v : Fin 7, ∑ k : Fin 8, ∑ l : Fin 8, ∑ s ∈ Finset.univ.erase v, F v s k l :=
                  Finset.sum_comm
              _ = ∑ v : Fin 7, ∑ k : Fin 8, ∑ s ∈ Finset.univ.erase v, ∑ l : Fin 8, F v s k l :=
                  Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ v : Fin 7, ∑ s ∈ Finset.univ.erase v, ∑ k : Fin 8, ∑ l : Fin 8, F v s k l :=
                  Finset.sum_congr rfl fun v _ => Finset.sum_comm
          rw [hsw]
          have hin : ∀ v : Fin 7,
              (∑ s ∈ Finset.univ.erase v, d s * (∑ k : Fin 8, ∑ l : Fin 8,
                Dterm (J s * J v) (J s) i j k l * (J r0 * J t0) k l)) =
              if v = r0 then -20 * d r0 * J t0 i j
              else if v = t0 then -20 * d r0 * J r0 i j
              else 0 := by
            intro v
            by_cases hvr : v = r0
            · subst hvr
              rw [Finset.sum_eq_single t0]
              · rw [contract_Dterm_JJ_rt hJ1 hJ2 hJ3 v t0 t0 v hrt hrt.symm i j, hdt0]
                simp; ring
              · intro s hs hst
                have hsr : s ≠ v := Finset.ne_of_mem_erase hs
                rw [hdz s hsr hst, zero_mul]
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ _⟩) h
            · by_cases hvt : v = t0
              · subst hvt
                rw [Finset.sum_eq_single r0]
                · rw [contract_Dterm_JJ_rt hJ1 hJ2 hJ3 r0 v r0 v hrt hrt i j]
                  simp [hrt.symm]; ring
                · intro s hs hsr
                  have hst : s ≠ v := Finset.ne_of_mem_erase hs
                  rw [hdz s hsr hst, zero_mul]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨hrt, Finset.mem_univ _⟩) h
              · simp only [hvr, hvt, ↓reduceIte]
                refine Finset.sum_eq_zero fun s hs => ?_
                rw [contract_Dterm_JJ_rt hJ1 hJ2 hJ3 r0 t0 s v hrt (Finset.ne_of_mem_erase hs) i j]
                simp [hvr, hvt]
          simp_rw [hin]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
          have ht0m : t0 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ ht0m]
          have hzero : (∑ x ∈ (Finset.univ.erase r0).erase t0,
              a x q * (if x = r0 then -20 * d r0 * J t0 i j
                else if x = t0 then -20 * d r0 * J r0 i j else 0)) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
          rw [hzero, add_zero]
          have har := congrFun ha_r0 q; have hat := congrFun ha_t0 q
          simp only [Pi.smul_apply, smul_eq_mul] at har hat
          simp only [↓reduceIte, hrt.symm, har, hat]; ring
        have hT2 : (∑ k : Fin 8, ∑ l : Fin 8,
            2 * (∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
              Dterm (J p.val.1) (J p.val.2) i j k l) * (J r0 * J t0) k l) =
            ∑ s ∈ rest,
              ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) q * (J t0 * J s) i j +
               (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) q * (J r0 * J s) i j) := by
          have hsw : (∑ k : Fin 8, ∑ l : Fin 8,
              2 * (∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                Dterm (J p.val.1) (J p.val.2) i j k l) * (J r0 * J t0) k l) =
              2 * ∑ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J p.val.1) (J p.val.2) i j k l * (J r0 * J t0) k l) := by
            let G : Pairs7 → Fin 8 → Fin 8 → ℝ := fun p k l =>
              2 * ((d p.val.2 - d p.val.1) * (b p.val.1 p.val.2 q *
                (Dterm (J p.val.1) (J p.val.2) i j k l * (J r0 * J t0) k l)))
            simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            change (∑ k : Fin 8, ∑ l : Fin 8, ∑ p : Pairs7, G p k l) =
              ∑ p : Pairs7, ∑ k : Fin 8, ∑ l : Fin 8, G p k l
            calc (∑ k : Fin 8, ∑ l : Fin 8, ∑ p : Pairs7, G p k l)
                = ∑ k : Fin 8, ∑ p : Pairs7, ∑ l : Fin 8, G p k l :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ p : Pairs7, ∑ k : Fin 8, ∑ l : Fin 8, G p k l := Finset.sum_comm
          rw [hsw, Finset.mul_sum]
          have hpv : ∀ p : Pairs7,
              2 * ((d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q *
                (∑ k : Fin 8, ∑ l : Fin 8, Dterm (J p.val.1) (J p.val.2) i j k l * (J r0 * J t0) k l)) =
              (if p.val.1 = r0 ∧ p.val.2 ≠ t0 then (48 / 5 * d r0) * ((J r0 * J p.val.2) *ᵥ u) q * (J t0 * J p.val.2) i j else 0) +
              (if p.val.2 = r0 ∧ p.val.1 ≠ t0 then (48 / 5 * d r0) * ((J r0 * J p.val.1) *ᵥ u) q * (J t0 * J p.val.1) i j else 0) +
              (if p.val.1 = t0 ∧ p.val.2 ≠ r0 then (48 / 5 * d r0) * ((J t0 * J p.val.2) *ᵥ u) q * (J r0 * J p.val.2) i j else 0) +
              (if p.val.2 = t0 ∧ p.val.1 ≠ r0 then (48 / 5 * d r0) * ((J t0 * J p.val.1) *ᵥ u) q * (J r0 * J p.val.1) i j else 0) := by
            intro p
            have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
            rw [contract_Dterm_J_rt hJ1 hJ2 hJ3 r0 t0 p.val.1 p.val.2 hrt hne i j]
            by_cases h1r : p.val.1 = r0
            · by_cases h2t : p.val.2 = t0
              · simp [h1r, h2t, hrt, hrt.symm]
              · have hm : p.val.2 ∈ rest := Finset.mem_erase.mpr ⟨h2t, Finset.mem_erase.mpr ⟨by rw [← h1r]; exact hne.symm, Finset.mem_univ _⟩⟩
                have hbr := congrFun (hb_r0 p.val.2 hm) q; simp only [Pi.smul_apply, smul_eq_mul] at hbr
                rw [h1r] at hne ⊢
                simp [h1r, h2t, hrt, hrt.symm, hne.symm, hdz p.val.2 hne.symm h2t, hbr]; ring
            · by_cases h1t : p.val.1 = t0
              · by_cases h2r : p.val.2 = r0
                · simp [h1t, h2r, hrt, hrt.symm]
                · have hm : p.val.2 ∈ rest := Finset.mem_erase.mpr ⟨by rw [← h1t]; exact hne.symm, Finset.mem_erase.mpr ⟨h2r, Finset.mem_univ _⟩⟩
                  have hbt := congrFun (hb_t0 p.val.2 hm) q; simp only [Pi.smul_apply, smul_eq_mul] at hbt
                  rw [h1t] at hne ⊢
                  simp [h1t, h2r, hrt, hrt.symm, hne.symm, hdz p.val.2 h2r hne.symm, hdt0, hbt]; ring
              · by_cases h2r : p.val.2 = r0
                · have hm : p.val.1 ∈ rest := Finset.mem_erase.mpr ⟨h1t, Finset.mem_erase.mpr ⟨h1r, Finset.mem_univ _⟩⟩
                  have hsk := congrFun (hb_skew r0 p.val.1 (Ne.symm h1r)) q; simp only [Pi.neg_apply] at hsk
                  have hbr := congrFun (hb_r0 p.val.1 hm) q; simp only [Pi.smul_apply, smul_eq_mul] at hbr
                  simp [h1r, h1t, h2r, hrt, hrt.symm, hdz p.val.1 h1r h1t, hsk, hbr]; ring
                · by_cases h2t : p.val.2 = t0
                  · have hm : p.val.1 ∈ rest := Finset.mem_erase.mpr ⟨h1t, Finset.mem_erase.mpr ⟨h1r, Finset.mem_univ _⟩⟩
                    have hsk := congrFun (hb_skew t0 p.val.1 (Ne.symm h1t)) q; simp only [Pi.neg_apply] at hsk
                    have hbt := congrFun (hb_t0 p.val.1 hm) q; simp only [Pi.smul_apply, smul_eq_mul] at hbt
                    simp [h1r, h1t, h2r, h2t, hrt, hrt.symm, hdz p.val.1 h1r h1t, hdt0, hsk, hbt]; ring
                  · simp [h1r, h1t, h2r, h2t]
          simp_rw [hpv, Finset.sum_add_distrib]
          have hpair_sum : ∀ (x y : Fin 7) (hxy : x ≠ y) (f : Fin 7 → ℝ),
              (∑ p : Pairs7, if p.val.1 = x ∧ p.val.2 ≠ y then f p.val.2 else 0) +
              (∑ p : Pairs7, if p.val.2 = x ∧ p.val.1 ≠ y then f p.val.1 else 0) =
              ∑ s ∈ (Finset.univ.erase x).erase y, f s := by
            intro x y hxy f
            have hs1 : (∑ p : Pairs7, if p.val.1 = x ∧ p.val.2 ≠ y then f p.val.2 else 0) =
                ∑ s ∈ ((Finset.univ.erase x).erase y).filter (fun s => x < s), f s := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun p _ => p.val.2) ?_ ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hp ⊢
                exact ⟨⟨hp.2, ne_of_gt (hp.1 ▸ p.property)⟩, hp.1 ▸ p.property⟩
              · intro p1 hp1 p2 hp2 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
                exact Subtype.ext (Prod.ext (by rw [hp1.1, hp2.1]) h2)
              · intro s hs; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hs
                exact ⟨⟨(x, s), hs.2⟩, by simp [hs.1.1], rfl⟩
              · intro _ _; rfl
            have hs2 : (∑ p : Pairs7, if p.val.2 = x ∧ p.val.1 ≠ y then f p.val.1 else 0) =
                ∑ s ∈ ((Finset.univ.erase x).erase y).filter (fun s => s < x), f s := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun p _ => p.val.1) ?_ ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hp ⊢
                exact ⟨⟨hp.2, ne_of_lt (hp.1 ▸ p.property)⟩, hp.1 ▸ p.property⟩
              · intro p1 hp1 p2 hp2 h1
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
                exact Subtype.ext (Prod.ext h1 (by rw [hp1.1, hp2.1]))
              · intro s hs; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hs
                exact ⟨⟨(s, x), hs.2⟩, by simp [hs.1.1], rfl⟩
              · intro _ _; rfl
            rw [hs1, hs2, ← Finset.sum_union (Finset.disjoint_filter.mpr fun s _ h1 h2 => not_lt_of_gt h1 h2)]
            congr 1; ext s
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with h | h
              · exact Or.inr ⟨⟨h1, h2⟩, h⟩
              · exact Or.inl ⟨⟨h1, h2⟩, h⟩
          have hp1 := hpair_sum r0 t0 hrt (fun s => (48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) q * (J t0 * J s) i j)
          have hp2 := hpair_sum t0 r0 hrt.symm (fun s => (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) q * (J r0 * J s) i j)
          have hswap_e : (Finset.univ.erase t0).erase r0 = rest := by
            ext s; simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true, true_and, and_comm]
          rw [hswap_e] at hp2
          linarith
        rw [hT1, hT2, Finset.sum_add_distrib]
      -- Trace B(C) against J r0 to get -768 * d r0 * (J t0 *ᵥ u) = 0
      have hB_C : ∀ q i j : Fin 8, C q i j + C i j q + C j q i = 0 := fun q i j => by
        simp only [C]
        have h : (∑ k : Fin 8, ∑ l : Fin 8, (D q i j k l + D i j q k l + D j q i k l) * (J r0 * J t0) k l) = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [hB q i j k l, zero_mul]
        simp only [add_mul, Finset.sum_add_distrib] at h; linarith
      have hu0 : u = 0 := by
        have hJt0u : J t0 *ᵥ u = 0 := by
          ext q
          have htr : (∑ i : Fin 8, ∑ j : Fin 8, (C q i j + C i j q + C j q i) * J r0 i j) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hB_C q i j, zero_mul]
          have hskew_prod : ∀ x y : Fin 7, x ≠ y → (J x * J y).transpose = -(J x * J y) := fun x y hxy => by
            rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, hJ3 y x hxy.symm]
          have htr_r0 : (∑ i : Fin 8, ∑ j : Fin 8,
              ((-240 * d r0) * (J t0 *ᵥ u) q * J r0 i j +
               (-240 * d r0) * (J t0 *ᵥ u) i * J r0 j q +
               (-240 * d r0) * (J t0 *ᵥ u) j * J r0 q i) * J r0 i j) =
              -1440 * d r0 * (J t0 *ᵥ u) q := by
            have := trace_cyc_term (hJ1 r0) (hJ1 r0) ((-240 * d r0) • (J t0 *ᵥ u)) q
            simp only [trace_mul_skew_self (hJ1 r0) (hJ2 r0), hJ2 r0, Matrix.neg_mulVec,
              Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this
            linarith
          have htr_t0 : (∑ i : Fin 8, ∑ j : Fin 8,
              ((-240 * d r0) * (J r0 *ᵥ u) q * J t0 i j +
               (-240 * d r0) * (J r0 *ᵥ u) i * J t0 j q +
               (-240 * d r0) * (J r0 *ᵥ u) j * J t0 q i) * J r0 i j) =
              480 * d r0 * (J t0 *ᵥ u) q := by
            have := trace_cyc_term (hJ1 t0) (hJ1 r0) ((-240 * d r0) • (J r0 *ᵥ u)) q
            have ht0 : Matrix.trace ((J t0).transpose * J r0) = 0 := by
              rw [hJ1 t0, neg_mul, Matrix.trace_neg, trace_prod2_zero hJ2 hJ3 hrt.symm, neg_zero]
            have hm : (J t0 * J r0) *ᵥ (J r0 *ᵥ u) = -(J t0 *ᵥ u) := by
              rw [Matrix.mulVec_mulVec, mul_assoc, hJ2 r0, mul_neg, mul_one, Matrix.neg_mulVec]
            simp only [ht0, Matrix.mulVec_smul, hm, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this
            linarith
          have htr_s1 : ∀ s ∈ rest, (∑ i : Fin 8, ∑ j : Fin 8,
              ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) q * (J t0 * J s) i j +
               (48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) i * (J t0 * J s) j q +
               (48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) j * (J t0 * J s) q i) * J r0 i j) =
              96 / 5 * d r0 * (J t0 *ᵥ u) q := by
            intro s hs
            have hst : s ≠ t0 := (Finset.mem_erase.mp hs).1
            have hsr : s ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have := trace_cyc_term (hskew_prod t0 s hst.symm) (hJ1 r0)
              ((48 / 5 * d r0) • ((J r0 * J s) *ᵥ u)) q
            have ht0 : Matrix.trace ((J t0 * J s).transpose * J r0) = 0 := by
              rw [hskew_prod t0 s hst.symm, neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm,
                trace_prod3_zero hJ1 hJ2 hJ3 r0 t0 s hst.symm, neg_zero]
            have hm : (J t0 * J s * J r0) *ᵥ ((J r0 * J s) *ᵥ u) = J t0 *ᵥ u := by
              rw [Matrix.mulVec_mulVec]
              have : (J t0 * J s * J r0) * (J r0 * J s) = J t0 := by
                calc (J t0 * J s * J r0) * (J r0 * J s)
                    = J t0 * J s * (J r0 * J r0) * J s := by simp only [mul_assoc]
                  _ = -(J t0 * (J s * J s)) := by rw [hJ2 r0]; simp only [mul_neg, neg_mul, mul_one, mul_assoc]
                  _ = J t0 := by rw [hJ2 s]; simp only [mul_neg, mul_one, neg_neg]
              rw [this]
            simp only [ht0, Matrix.mulVec_smul, hm, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have htr_s2 : ∀ s ∈ rest, (∑ i : Fin 8, ∑ j : Fin 8,
              ((48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) q * (J r0 * J s) i j +
               (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) i * (J r0 * J s) j q +
               (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) j * (J r0 * J s) q i) * J r0 i j) =
              96 / 5 * d r0 * (J t0 *ᵥ u) q := by
            intro s hs
            have hst : s ≠ t0 := (Finset.mem_erase.mp hs).1
            have hsr : s ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have := trace_cyc_term (hskew_prod r0 s hsr.symm) (hJ1 r0)
              ((48 / 5 * d r0) • ((J t0 * J s) *ᵥ u)) q
            have ht0 : Matrix.trace ((J r0 * J s).transpose * J r0) = 0 := by
              rw [hskew_prod r0 s hsr.symm, neg_mul, Matrix.trace_neg,
                mul_assoc, hJ3 s r0 hsr, mul_neg, ← mul_assoc, hJ2 r0, neg_mul, one_mul,
                neg_neg, trace_skew_zero (hJ1 s), neg_zero]
            have hm : (J r0 * J s * J r0) *ᵥ ((J t0 * J s) *ᵥ u) = J t0 *ᵥ u := by
              rw [Matrix.mulVec_mulVec]
              have : (J r0 * J s * J r0) * (J t0 * J s) = J t0 := by
                calc (J r0 * J s * J r0) * (J t0 * J s)
                    = (J r0 * (J s * J r0)) * (J t0 * J s) := by rw [mul_assoc (J r0) (J s) (J r0)]
                  _ = (-(J r0 * J r0) * J s) * (J t0 * J s) := by
                        rw [hJ3 s r0 hsr, mul_neg, ← mul_assoc (J r0) (J r0) (J s), ← neg_mul]
                  _ = J s * (J t0 * J s) := by rw [hJ2 r0]; simp only [neg_neg, one_mul, mul_assoc]
                  _ = -(J s * J s) * J t0 := by
                        rw [hJ3 t0 s hst.symm, mul_neg, ← mul_assoc (J s) (J s) (J t0), ← neg_mul]
                  _ = J t0 := by rw [hJ2 s]; simp only [neg_neg, one_mul]
              rw [this]
            simp only [ht0, Matrix.mulVec_smul, hm, Pi.smul_apply, smul_eq_mul] at this
            linarith
          have hexp_tr : (∑ i : Fin 8, ∑ j : Fin 8, (C q i j + C i j q + C j q i) * J r0 i j) =
              -768 * d r0 * (J t0 *ᵥ u) q := by
            simp_rw [hC_eq, add_assoc]
            simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
            have hs_sw : (∑ i : Fin 8, ∑ j : Fin 8, ∑ s ∈ rest,
                ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) q * (J t0 * J s) i j * J r0 i j +
                 (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) q * (J r0 * J s) i j * J r0 i j)) +
                (∑ i : Fin 8, ∑ j : Fin 8, ∑ s ∈ rest,
                ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) i * (J t0 * J s) j q * J r0 i j +
                 (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) i * (J r0 * J s) j q * J r0 i j)) +
                (∑ i : Fin 8, ∑ j : Fin 8, ∑ s ∈ rest,
                ((48 / 5 * d r0) * ((J r0 * J s) *ᵥ u) j * (J t0 * J s) q i * J r0 i j +
                 (48 / 5 * d r0) * ((J t0 * J s) *ᵥ u) j * (J r0 * J s) q i * J r0 i j)) =
                ∑ s ∈ rest, (96 / 5 * d r0 * (J t0 *ᵥ u) q + 96 / 5 * d r0 * (J t0 *ᵥ u) q) := by
              simp_rw [← Finset.sum_add_distrib]
              calc (∑ i : Fin 8, ∑ j : Fin 8, ∑ s ∈ rest, _)
                  = ∑ i : Fin 8, ∑ s ∈ rest, ∑ j : Fin 8, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ s ∈ rest, ∑ i : Fin 8, ∑ j : Fin 8, _ := Finset.sum_comm
                _ = ∑ s ∈ rest, (96 / 5 * d r0 * (J t0 *ᵥ u) q + 96 / 5 * d r0 * (J t0 *ᵥ u) q) := by
                    refine Finset.sum_congr rfl fun s hs => ?_
                    rw [← congrArg₂ (· + ·) (htr_s1 s hs) (htr_s2 s hs)]
                    simp only [add_mul, Finset.sum_add_distrib]
                    abel
            have hs_eq : (∑ s ∈ rest, (96 / 5 * d r0 * (J t0 *ᵥ u) q +
                96 / 5 * d r0 * (J t0 *ᵥ u) q)) = 192 * d r0 * (J t0 *ᵥ u) q := by
              rw [Finset.sum_const, hrest_card, nsmul_eq_mul]; ring
            simp only [add_mul, Finset.sum_add_distrib] at htr_r0 htr_t0
            simp only [Finset.sum_add_distrib] at hs_sw hs_eq
            linarith [htr_r0, htr_t0, hs_sw, hs_eq]
          have : -768 * d r0 * (J t0 *ᵥ u) q = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hdr0)
        have h1 := congrArg (J t0 *ᵥ ·) hJt0u
        rw [Matrix.mulVec_mulVec, hJ2 t0, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact neg_eq_zero.mp h1
      have hw0 : ∀ s : Fin 7, w s = 0 := fun s => by
        by_cases hsr : s = r0
        · rw [hsr, hw_r0, hu0, smul_zero]
        · by_cases hst : s = t0
          · rw [hst, hw_t0, hu0, smul_zero]
          · rw [hw_rest s (Finset.mem_erase.mpr ⟨hst, Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ _⟩⟩), hu0]
      intro q i j k l
      rw [hD_exp]
      have hA0 : ∀ t : Fin 7, a t q = 0 := fun t => by
        rw [ha_from_w t, hw0 t, Matrix.mulVec_zero, neg_zero, Pi.zero_apply]
      have hB0 : ∀ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q = 0 := fun p => by
        by_cases hdeq : d p.val.1 = d p.val.2
        · rw [hdeq, sub_self, zero_mul]
        · have hr := congrFun (hrel p.val.1 p.val.2 (ne_of_lt p.property)) q
          rw [hw0 p.val.2, Matrix.mulVec_zero, smul_zero] at hr
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
          rw [(mul_eq_zero.mp hr).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hdeq)), mul_zero]
      rw [Finset.sum_eq_zero fun t _ => by rw [hA0 t, zero_mul],
          Finset.sum_eq_zero fun p _ => by rw [hB0 p, zero_mul]]
      ring
    -- Apply kill_scalar to each coordinate q : Fin 8 (not 5+1+1 sym)
    have hkill : ∀ t : Fin 7,
        a t = 0 ∨ ((∃ lam : ℝ, ∀ s : Fin 7, s ≠ t → d s = lam) ∧
          ∀ r : Fin 7, r ≠ t → 6 * d r + d t = 0) := by
      intro t
      by_cases hout : (∃ lam : ℝ, ∀ s : Fin 7, s ≠ t → d s = lam) ∧
          ∀ r : Fin 7, r ≠ t → 6 * d r + d t = 0
      · exact Or.inr hout
      · left
        have hw0 : w t = 0 := by
          ext q
          have hk := kill_scalar d hd_sum hnc h511 (fun s => w s q)
            (fun r => by
              have := congrFun (hsum_w r) q
              simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this)
            (fun r s hrs => by
              have := congrFun (hpair_w r s hrs) q
              simpa [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using this)
            (fun r s hrs hdeq => by
              have := congrFun (heq_w r s hrs hdeq) q
              simpa [Pi.smul_apply, smul_eq_mul] using this) t
          exact hk.resolve_right hout
        rw [ha_from_w t, hw0, Matrix.mulVec_zero, neg_zero]
    -- Conclude every term in hD_exp vanishes!
    intro q i j k l
    rw [hD_exp]
    have hA_zero : ∀ t : Fin 7,
        a t q * (∑ s ∈ Finset.univ.erase t, d s * Dterm (J s * J t) (J s) i j k l) = 0 := by
      intro t
      rcases hkill t with hat | ⟨⟨lam, hlam⟩, _⟩
      · rw [hat]; simp
      · have hs0 : (∑ s ∈ Finset.univ.erase t, d s * Dterm (J s * J t) (J s) i j k l) = 0 := by
          rw [Finset.sum_congr rfl fun s hs => by rw [hlam s (Finset.ne_of_mem_erase hs)]]
          rw [← Finset.mul_sum]
          have htot := sum_Dterm_comm_zero hw4 h012 h3456 (hJ1 t) i j k l
          have hsplit : ∑ s : Fin 7, Dterm (J s * J t - J t * J s) (J s) i j k l =
              2 * ∑ s ∈ Finset.univ.erase t, Dterm (J s * J t) (J s) i j k l := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
            simp only [sub_self, Dterm, Matrix.zero_apply, zero_mul, mul_zero, add_zero, sub_zero,
              zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hne : s ≠ t := Finset.ne_of_mem_erase hs
            rw [comm_J_J hJ3 s t]; simp only [hne, ↓reduceIte, Dterm, Matrix.smul_apply,
              smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
          rw [hsplit] at htot
          have : ∑ s ∈ Finset.univ.erase t, Dterm (J s * J t) (J s) i j k l = 0 := by linarith
          rw [this, mul_zero]
        rw [hs0, mul_zero]
    have hB_zero : ∀ p : Pairs7, (d p.val.2 - d p.val.1) * b p.val.1 p.val.2 q = 0 := by
      intro p
      by_cases hdeq : d p.val.1 = d p.val.2
      · rw [hdeq, sub_self, zero_mul]
      · have hr := congrFun (hrel p.val.1 p.val.2 (ne_of_lt p.property)) q
        simp only [Pi.smul_apply, smul_eq_mul] at hr
        have hrhs : (6 * d p.val.1 + d p.val.2) * ((J p.val.1 * J p.val.2) *ᵥ w p.val.2) q = 0 := by
          rcases hkill p.val.2 with ha0 | ⟨_, h6⟩
          · have hw0 : w p.val.2 = 0 := by simp [w, ha0]
            rw [hw0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
          · rw [h6 p.val.1 (ne_of_lt p.property), zero_mul]
        rw [hrhs] at hr
        have hb0 : b p.val.1 p.val.2 q = 0 :=
          (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hdeq))
        rw [hb0, mul_zero]
    rw [Finset.sum_eq_zero fun t _ => hA_zero t, Finset.sum_eq_zero fun p _ => by rw [hB_zero p, zero_mul]]
    ring
  · push Not at hnc
    have hd0 : ∀ s : Fin 7, d s = 0 := fun s => by
      have : ∑ t : Fin 7, d t = 7 * d s := by
        rw [Finset.sum_congr rfl fun t _ => hnc t s]
        simp [nsmul_eq_mul]
      linarith
    intro q i j k l; rw [hD_d]; simp [hd0]

private lemma M_lin_skew (u : Fin 4 → ℝ) :
    (∑ b : Fin 4, u b • M ⟨b.val + 3, by omega⟩).transpose =
      -(∑ b : Fin 4, u b • M ⟨b.val + 3, by omega⟩) := by
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, M_skew, smul_neg, Finset.sum_neg_distrib]

private lemma J7_props {w4 : Fin 4 → Fin 4 → ℝ} {J' : Fin 7 → Matrix (Fin 8) (Fin 8) ℝ}
    (hw4 : ∀ a b, w4 a ⬝ᵥ w4 b = if a = b then 1 else 0)
    (h012 : ∀ s : Fin 3, J' ⟨s.val, by omega⟩ = M ⟨s.val, by omega⟩)
    (h3456 : ∀ a : Fin 4, J' ⟨a.val + 3, by omega⟩ = ∑ b : Fin 4, w4 a b • M ⟨b.val + 3, by omega⟩) :
    (∀ s, (J' s).transpose = -J' s) ∧
    (∀ s, J' s * J' s = -1) ∧
    (∀ s t, s ≠ t → J' s * J' t = -(J' t * J' s)) := by
  have h1 : ∀ s : Fin 7, (J' s).transpose = -J' s := by
    intro s
    by_cases hs : s.val < 3
    · have : J' s = M s := by simpa using h012 ⟨s.val, hs⟩
      rw [this, M_skew]
    · have : J' s = ∑ b : Fin 4, w4 ⟨s.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩ := by
        simpa [Nat.sub_add_cancel (by omega : 3 ≤ s.val)] using h3456 ⟨s.val - 3, by omega⟩
      rw [this, M_lin_skew]
  have hrule : ∀ s t : Fin 7,
      J' s * J' t + J' t * J' s = if s = t then -(2 : ℝ) • 1 else 0 := by
    intro s t
    by_cases hs : s.val < 3 <;> by_cases ht : t.val < 3
    · rw [show J' s = M s by simpa using h012 ⟨s.val, hs⟩,
        show J' t = M t by simpa using h012 ⟨t.val, ht⟩, M_mul_rule]
    · rw [show J' s = M s by simpa using h012 ⟨s.val, hs⟩,
        show J' t = ∑ b : Fin 4, w4 ⟨t.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩ by
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ t.val)] using h3456 ⟨t.val - 3, by omega⟩]
      have hne : s ≠ t := fun e => ht (e ▸ hs)
      simp only [hne, ↓reduceIte, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← smul_add, M_mul_rule]
      simp [show s ≠ ⟨b.val + 3, by omega⟩ from fun e => by
        have := congrArg Fin.val e; dsimp at this; omega]
    · rw [show J' s = ∑ b : Fin 4, w4 ⟨s.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩ by
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ s.val)] using h3456 ⟨s.val - 3, by omega⟩,
        show J' t = M t by simpa using h012 ⟨t.val, ht⟩]
      have hne : s ≠ t := fun e => hs (e.symm ▸ ht)
      simp only [hne, ↓reduceIte, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← smul_add, M_mul_rule]
      simp [show (⟨b.val + 3, by omega⟩ : Fin 7) ≠ t from fun e => by
        have := congrArg Fin.val e; dsimp at this; omega]
    · rw [show J' s = ∑ b : Fin 4, w4 ⟨s.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩ by
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ s.val)] using h3456 ⟨s.val - 3, by omega⟩,
        show J' t = ∑ b : Fin 4, w4 ⟨t.val - 3, by omega⟩ b • M ⟨b.val + 3, by omega⟩ by
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ t.val)] using h3456 ⟨t.val - 3, by omega⟩,
        M_lin_anticomm, hw4]
      by_cases hst : s = t
      · subst hst; simp
      · have hne : (⟨s.val - 3, by omega⟩ : Fin 4) ≠ ⟨t.val - 3, by omega⟩ := by
          intro e; apply hst; exact Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)
        simp [hst, hne]
  refine ⟨h1, fun s => ?_, fun s t hst => ?_⟩
  · have h := hrule s s; simp only [↓reduceIte] at h
    ext i j; have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
    linarith
  · have h := hrule s t; simp only [hst, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h

private lemma Dterm_conj_U (U K J : Matrix (Fin 8) (Fin 8) ℝ) (i j k l : Fin 8) :
    (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * U b j * U c k * U d l * Dterm K J a b c d) =
    Dterm (U.transpose * K * U) (U.transpose * J * U) i j k l := by
  have hbil : ∀ (X Y : Matrix (Fin 8) (Fin 8) ℝ) (p q r t : Fin 8),
      (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        U a p * U b q * U c r * U d t * (X a d * Y b c)) =
      (U.transpose * X * U) p t * (U.transpose * Y * U) q r := by
    intro X Y p q r t
    have hent : ∀ (Z : Matrix (Fin 8) (Fin 8) ℝ) (x y : Fin 8),
        (U.transpose * Z * U) x y = ∑ u : Fin 8, ∑ v : Fin 8, U u x * U v y * Z u v := by
      intro Z x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hent X p t, hent Y q r, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hlhs : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        U a p * U b q * U c r * U d t * (X a d * Y b c)) =
        ∑ a : Fin 8, ∑ d : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
          U a p * U d t * X a d * (U b q * U c r * Y b c) :=
      Finset.sum_congr rfl fun a _ => by
        calc (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
              U a p * U b q * U c r * U d t * (X a d * Y b c))
            = ∑ b : Fin 8, ∑ d : Fin 8, ∑ c : Fin 8,
                U a p * U b q * U c r * U d t * (X a d * Y b c) :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ d : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
                U a p * U b q * U c r * U d t * (X a d * Y b c) := Finset.sum_comm
          _ = ∑ d : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
                U a p * U d t * X a d * (U b q * U c r * Y b c) :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => by ring
    rw [hlhs]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have e1 := hbil K J i j k l
  have e2 := hbil J K i j k l
  have e3 : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * U b j * U c k * U d l * (K b d * J a c)) =
      (U.transpose * K * U) j l * (U.transpose * J * U) i k := by
    rw [← hbil K J j i k l]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e4 : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * U b j * U c k * U d l * (J b d * K a c)) =
      (U.transpose * J * U) j l * (U.transpose * K * U) i k := by
    rw [← hbil J K j i k l]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e5 : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * U b j * U c k * U d l * (K a b * J c d)) =
      (U.transpose * K * U) i j * (U.transpose * J * U) k l := by
    rw [← hbil K J i k l j]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
          U a i * U b j * U c k * U d l * (K a b * J c d))
        = ∑ c : Fin 8, ∑ b : Fin 8, ∑ d : Fin 8,
            U a i * U b j * U c k * U d l * (K a b * J c d) := Finset.sum_comm
      _ = ∑ c : Fin 8, ∑ d : Fin 8, ∑ b : Fin 8,
            U a i * U b j * U c k * U d l * (K a b * J c d) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c : Fin 8, ∑ d : Fin 8, ∑ b : Fin 8,
            U a i * U c k * U d l * U b j * (K a b * J c d) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun b _ => by ring
  have e6 : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * U b j * U c k * U d l * (J a b * K c d)) =
      (U.transpose * J * U) i j * (U.transpose * K * U) k l := by
    rw [← hbil J K i k l j]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
          U a i * U b j * U c k * U d l * (J a b * K c d))
        = ∑ c : Fin 8, ∑ b : Fin 8, ∑ d : Fin 8,
            U a i * U b j * U c k * U d l * (J a b * K c d) := Finset.sum_comm
      _ = ∑ c : Fin 8, ∑ d : Fin 8, ∑ b : Fin 8,
            U a i * U b j * U c k * U d l * (J a b * K c d) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c : Fin 8, ∑ d : Fin 8, ∑ b : Fin 8,
            U a i * U c k * U d l * U b j * (J a b * K c d) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun b _ => by ring
  simp only [Dterm, mul_sub, mul_add, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (K a d * J b c))))) =
      (U.transpose * K * U) i l * (U.transpose * J * U) j k := by
    rw [← e1]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e2' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (J a d * K b c))))) =
      (U.transpose * J * U) i l * (U.transpose * K * U) j k := by
    rw [← e2]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e3' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (K b d * J a c))))) =
      (U.transpose * K * U) j l * (U.transpose * J * U) i k := by
    rw [← e3]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e4' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (J b d * K a c))))) =
      (U.transpose * J * U) j l * (U.transpose * K * U) i k := by
    rw [← e4]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have e5' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (2 * (K a b * J c d)))))) =
      2 * ((U.transpose * K * U) i j * (U.transpose * J * U) k l) := by
    rw [← e5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have e6' : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      U a i * (U b j * (U c k * (U d l * (2 * (J a b * K c d)))))) =
      2 * ((U.transpose * J * U) i j * (U.transpose * K * U) k l) := by
    rw [← e6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e1', e2', e3', e4', e5', e6']; simp only [mul_assoc]

end OMA.H2Proof

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro m c J A D hm hJ1 hJ2 hJ3 hq hA hD hB
  obtain ⟨hm7, U, w4, J', hUtU, hUUt, hw4, h012, h3456, hJext⟩ :=
    OMA.H2Proof.extend_to_seven hm J hJ1 hJ2 hJ3 hq
  obtain ⟨hJ'1, hJ'2, hJ'3⟩ := OMA.H2Proof.J7_props hw4 h012 h3456
  let c' : Fin 7 → ℝ := fun s => if hs : s.val < m then c ⟨s.val, hs⟩ else 0
  let A' : Fin 8 → Matrix (Fin 8) (Fin 8) ℝ := fun q =>
    ∑ p : Fin 8, U p q • (U.transpose * A p * U)
  let D' : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ := fun q i j k l =>
    ∑ p : Fin 8, U p q * ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
      U a i * U b j * U c0 k * U d0 l * D p a b c0 d0
  have hA' : ∀ q, (A' q).transpose = -A' q := fun q => by
    simp only [A', Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, mul_neg, neg_mul, smul_neg, Finset.sum_neg_distrib, mul_assoc]
  have hcomm_U : ∀ (s : Fin m) (p : Fin 8),
      (U.transpose * J s * U) * (U.transpose * A p * U) -
        (U.transpose * A p * U) * (U.transpose * J s * U) =
      U.transpose * (J s * A p - A p * J s) * U := fun s p => by
    have hmid : ∀ X Y : Matrix (Fin 8) (Fin 8) ℝ,
        (U.transpose * X * U) * (U.transpose * Y * U) = U.transpose * (X * Y) * U := fun X Y => by
      calc (U.transpose * X * U) * (U.transpose * Y * U)
          = U.transpose * X * (U * U.transpose) * Y * U := by simp only [mul_assoc]
        _ = U.transpose * (X * Y) * U := by rw [hUUt, mul_one]; simp only [mul_assoc]
    rw [hmid, hmid, ← sub_mul, ← mul_sub]
  have hD' : ∀ q i j k l,
      D' q i j k l = ∑ s : Fin 7, c' s * OMA.H2Proof.Dterm (J' s * A' q - A' q * J' s) (J' s) i j k l := by
    intro q i j k l
    have hstep1 : D' q i j k l = ∑ p : Fin 8, U p q *
        ∑ s : Fin m, c s * OMA.H2Proof.Dterm (U.transpose * (J s * A p - A p * J s) * U)
          (U.transpose * J s * U) i j k l := by
      refine Finset.sum_congr rfl fun p _ => congrArg (U p q * ·) ?_
      have hpull : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
          U a i * U b j * U c0 k * U d0 l * D p a b c0 d0) =
          ∑ s : Fin m, c s * ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
            U a i * U b j * U c0 k * U d0 l *
              OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0 := by
        have h1 : ∀ a b c0 d0 : Fin 8,
            U a i * U b j * U c0 k * U d0 l * D p a b c0 d0 =
            ∑ s : Fin m, U a i * U b j * U c0 k * U d0 l *
              (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0) := fun a b c0 d0 => by
          rw [hD p, Finset.mul_sum]; rfl
        simp_rw [h1]
        calc (∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8, ∑ s : Fin m,
              U a i * U b j * U c0 k * U d0 l *
                (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0))
            = ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ s : Fin m, ∑ d0 : Fin 8,
                U a i * U b j * U c0 k * U d0 l *
                  (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c0 _ => Finset.sum_comm
          _ = ∑ a : Fin 8, ∑ b : Fin 8, ∑ s : Fin m, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
                U a i * U b j * U c0 k * U d0 l *
                  (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a : Fin 8, ∑ s : Fin m, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
                U a i * U b j * U c0 k * U d0 l *
                  (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ s : Fin m, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
                U a i * U b j * U c0 k * U d0 l *
                  (c s * OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0) :=
              Finset.sum_comm
          _ = ∑ s : Fin m, c s * ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
                U a i * U b j * U c0 k * U d0 l *
                  OMA.H2Proof.Dterm (J s * A p - A p * J s) (J s) a b c0 d0 :=
              Finset.sum_congr rfl fun s _ => by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun d0 _ => by ring
      rw [hpull]
      refine Finset.sum_congr rfl fun s _ => congrArg (c s * ·) ?_
      exact OMA.H2Proof.Dterm_conj_U U (J s * A p - A p * J s) (J s) i j k l
    rw [hstep1]
    simp_rw [← hcomm_U, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hm_to_7 : ∀ (f : Fin 7 → ℝ), (∑ s : Fin m, f ⟨s.val, by omega⟩) =
        ∑ s : Fin 7, if s.val < m then f s else 0 := fun f => by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => ⟨s.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro s _; simp [s.isLt]
      · intro s1 _ s2 _ h; exact Fin.ext (congrArg (fun x : Fin 7 => x.val) h)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨⟨s.val, hs⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    trans (∑ s : Fin 7, ∑ p : Fin 8, U p q *
        (c' s * OMA.H2Proof.Dterm (J' s * (U.transpose * A p * U) - (U.transpose * A p * U) * J' s)
          (J' s) i j k l))
    · have : (∑ s : Fin m, ∑ p : Fin 8, U p q * (c s * OMA.H2Proof.Dterm
          ((U.transpose * J s * U) * (U.transpose * A p * U) -
            (U.transpose * A p * U) * (U.transpose * J s * U))
          (U.transpose * J s * U) i j k l)) =
          ∑ s : Fin m, ∑ p : Fin 8, U p q * (c' ⟨s.val, by omega⟩ * OMA.H2Proof.Dterm
            (J' ⟨s.val, by omega⟩ * (U.transpose * A p * U) -
              (U.transpose * A p * U) * J' ⟨s.val, by omega⟩)
            (J' ⟨s.val, by omega⟩) i j k l) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => by
          rw [← hJext s (by omega)]; simp [c', s.isLt]
      rw [this, hm_to_7 (fun s => ∑ p : Fin 8, U p q * (c' s * OMA.H2Proof.Dterm
        (J' s * (U.transpose * A p * U) - (U.transpose * A p * U) * J' s)
        (J' s) i j k l))]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s.val < m <;> simp [hs, c']
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hlin : (∑ p : Fin 8, U p q • (J' s * (U.transpose * A p * U) -
          (U.transpose * A p * U) * J' s)) = J' s * A' q - A' q * J' s := by
        simp only [A', Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, ← Finset.sum_sub_distrib, smul_sub]
      rw [← hlin, OMA.H2Proof.Dterm_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [OMA.H2Proof.Dterm_smul_left]; ring
  have hB' : ∀ q i j k l, D' q i j k l + D' i j q k l + D' j q i k l = 0 := by
    intro q i j k l
    simp only [D']
    have hreord : ∀ (x y z : Fin 8),
        (∑ p : Fin 8, U p x * ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
          U a y * U b z * U c0 k * U d0 l * D p a b c0 d0) =
        ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
          U p x * U a y * U b z * U c0 k * U d0 l * D p a b c0 d0 := fun x y z => by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c0 _ =>
          Finset.sum_congr rfl fun d0 _ => by ring
    rw [hreord q i j, hreord i j q, hreord j q i]
    have hcyc2 : (∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
        U p i * U a j * U b q * U c0 k * U d0 l * D p a b c0 d0) =
        ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
          U p q * U a i * U b j * U c0 k * U d0 l * D a b p c0 d0 := by
      calc (∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
            U p i * U a j * U b q * U c0 k * U d0 l * D p a b c0 d0)
          = ∑ p : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p i * U a j * U b q * U c0 k * U d0 l * D p a b c0 d0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ b : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p i * U a j * U b q * U c0 k * U d0 l * D p a b c0 d0 := Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p q * U a i * U b j * U c0 k * U d0 l * D a b p c0 d0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c0 _ =>
                Finset.sum_congr rfl fun d0 _ => by ring
    have hcyc3 : (∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
        U p j * U a q * U b i * U c0 k * U d0 l * D p a b c0 d0) =
        ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
          U p q * U a i * U b j * U c0 k * U d0 l * D b p a c0 d0 := by
      calc (∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
            U p j * U a q * U b i * U c0 k * U d0 l * D p a b c0 d0)
          = ∑ a : Fin 8, ∑ p : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p j * U a q * U b i * U c0 k * U d0 l * D p a b c0 d0 := Finset.sum_comm
        _ = ∑ a : Fin 8, ∑ b : Fin 8, ∑ p : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p j * U a q * U b i * U c0 k * U d0 l * D p a b c0 d0 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p q * U a i * U b j * U c0 k * U d0 l * D b p a c0 d0 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c0 _ =>
                Finset.sum_congr rfl fun d0 _ => by ring
    rw [hcyc2, hcyc3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c0 _ => Finset.sum_eq_zero fun d0 _ => ?_
    have := hB p a b c0 d0
    linear_combination U p q * U a i * U b j * U c0 k * U d0 l * this
  have hD'0 := OMA.H2Proof.solve_seven hw4 h012 h3456 hJ'1 hJ'2 hJ'3 hA' hD' hB'
  -- Invert the orthogonal transformation U using U * Uᵀ = 1
  have hinv : ∀ (f : Fin 8 → ℝ),
      (∀ i : Fin 8, ∑ a : Fin 8, U a i * f a = 0) → ∀ a : Fin 8, f a = 0 := by
    intro f hf a
    have h : ∑ i : Fin 8, U a i * ∑ b : Fin 8, U b i * f b = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hf i, mul_zero]
    simp_rw [Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    have h2 : (∑ b : Fin 8, (∑ i : Fin 8, U a i * U b i) * f b) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hent : ∀ b : Fin 8, ∑ i : Fin 8, U a i * U b i = if a = b then 1 else 0 := fun b => by
      have := congrFun (congrFun hUUt a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    simp_rw [hent] at h2
    simpa using h2
  have h1 : ∀ q i j k d0 : Fin 8,
      ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
        U p q * U a i * U b j * U c0 k * D p a b c0 d0 = 0 := fun q i j k =>
    hinv _ fun l => by
      rw [← hD'0 q i j k l]
      simp only [D', Finset.mul_sum]
      calc (∑ d0 : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
            U d0 l * (U p q * U a i * U b j * U c0 k * D p a b c0 d0))
          = ∑ p : Fin 8, ∑ d0 : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
              U d0 l * (U p q * U a i * U b j * U c0 k * D p a b c0 d0) := Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ d0 : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
              U d0 l * (U p q * U a i * U b j * U c0 k * D p a b c0 d0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ d0 : Fin 8, ∑ c0 : Fin 8,
              U d0 l * (U p q * U a i * U b j * U c0 k * D p a b c0 d0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U d0 l * (U p q * U a i * U b j * U c0 k * D p a b c0 d0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8, ∑ d0 : Fin 8,
              U p q * (U a i * U b j * U c0 k * U d0 l * D p a b c0 d0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c0 _ =>
                Finset.sum_congr rfl fun d0 _ => by ring
  have h2 : ∀ q i j c0 d0 : Fin 8,
      ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, U p q * U a i * U b j * D p a b c0 d0 = 0 :=
    fun q i j c0 d0 =>
      hinv (fun c0 => ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
        U p q * U a i * U b j * D p a b c0 d0) (fun k => by
        rw [← h1 q i j k d0]
        simp_rw [Finset.mul_sum]
        calc (∑ c0 : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
              U c0 k * (U p q * U a i * U b j * D p a b c0 d0))
            = ∑ p : Fin 8, ∑ c0 : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
                U c0 k * (U p q * U a i * U b j * D p a b c0 d0) := Finset.sum_comm
          _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ c0 : Fin 8, ∑ b : Fin 8,
                U c0 k * (U p q * U a i * U b j * D p a b c0 d0) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
                U c0 k * (U p q * U a i * U b j * D p a b c0 d0) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c0 : Fin 8,
                U p q * U a i * U b j * U c0 k * D p a b c0 d0 :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c0 _ => by ring) c0
  have h3 : ∀ q i b c0 d0 : Fin 8,
      ∑ p : Fin 8, ∑ a : Fin 8, U p q * U a i * D p a b c0 d0 = 0 :=
    fun q i b c0 d0 =>
      hinv (fun b => ∑ p : Fin 8, ∑ a : Fin 8, U p q * U a i * D p a b c0 d0) (fun j => by
        rw [← h2 q i j c0 d0]
        simp_rw [Finset.mul_sum]
        calc (∑ b : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8,
              U b j * (U p q * U a i * D p a b c0 d0))
            = ∑ p : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8,
                U b j * (U p q * U a i * D p a b c0 d0) := Finset.sum_comm
          _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
                U b j * (U p q * U a i * D p a b c0 d0) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
                U p q * U a i * U b j * D p a b c0 d0 :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring) b
  have h4 : ∀ q a b c0 d0 : Fin 8, ∑ p : Fin 8, U p q * D p a b c0 d0 = 0 :=
    fun q a b c0 d0 =>
      hinv (fun a => ∑ p : Fin 8, U p q * D p a b c0 d0) (fun i => by
        rw [← h3 q i b c0 d0]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring) a
  intro p a b c0 d0
  exact hinv (fun p => D p a b c0 d0) (fun q => h4 q a b c0 d0) p
