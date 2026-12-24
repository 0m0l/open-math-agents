import OMAStatements.S_huckel_large_4k_annulenes_bond_alternation_stable
import Mathlib

/-!
For large `L` divisible by 4, every minimiser of the ring energy has period two.

1. `part1`, `part2`: `det (w - i A)` is a transfer-matrix trace minus twice the product of the bonds, and the sum of the
   `|eigenvalues|` is an integral over `w > 0` of its logarithm. `part3`, `part4`: the same for the infinite chain and the
   alternating ring.
2. `part5`: a chessboard (reflection) inequality for the ring with the sign of one bond flipped, with a strict form.
3. `part6`: minimisers of large rings are uniformly close to the alternating chain.
4. `part7`: the gain in the strict form is at least a power of `1 / L` times a sum `Qsum` measuring the distance from period
   two. `part8`: the cost of flipping the sign is exponentially small times the same `Qsum`.
5. `assembly`: hence `Qsum = 0` for large `L`, which gives period two.
-/

section

open MeasureTheory Filter Matrix

namespace Ann

/-! ### Part 1: the public statement -/

/-- The ring matrix: `t j` is the bond between sites `j` and `j + 1` (indices modulo `L`). -/
def ringMatrix {L : ℕ} (t : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)

theorem ringMatrix_isHermitian {L : ℕ} (t : ZMod L → ℝ) : (ringMatrix t).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [ringMatrix, add_comm]

/-- The sum of the absolute values of the eigenvalues. -/
noncomputable def absSum {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ℝ :=
  ∑ i, |(ringMatrix_isHermitian t).eigenvalues i|

/-- The Hückel energy plus the elastic energy. -/
noncomputable def energy (f : ℝ → ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ℝ :=
  - absSum t + ∑ j, f (t j)

/-- `f` is continuous on `[0, ∞)` and eventually at least `C t` with `C > 4`. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∃ C > (4 : ℝ), ∀ᶠ x in atTop, C * x ≤ f x

/-- The energy per site of the infinite chain with alternating bonds `x`, `y`. -/
noncomputable def bulk (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ))
    + (f x + f y) / 2

/-- The region `x ≥ y ≥ 0`. -/
def quadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}

/-- `t` is a minimiser of the ring energy over `[0, ∞)^L`. -/
def IsRingMin (f : ℝ → ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ ∀ t' : ZMod L → ℝ, (∀ j, 0 ≤ t' j) → energy f t ≤ energy f t'

def PeriodTwo {L : ℕ} (t : ZMod L → ℝ) : Prop := ∀ j, t (j + 2) = t j

/-- The conjecture. -/
def Conjecture : Prop :=
  ∀ f : ℝ → ℝ, Admissible f → ∀ x0 y0 : ℝ, (x0, y0) ∈ quadrant →
    IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant (x0, y0) →
    (∀ p ∈ quadrant, IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant p → p = (x0, y0)) →
    y0 < x0 →
    ∃ Lc : ℕ, ∀ (L : ℕ) [NeZero L], Lc ≤ L → 4 ∣ L →
      ∀ t : ZMod L → ℝ, IsRingMin f t → PeriodTwo t

/-! ### Part 2: objects of the proof -/

/-- The hypotheses of the conjecture, bundled. -/
structure Hyp (f : ℝ → ℝ) (x0 y0 : ℝ) : Prop where
  adm : Admissible f
  mem : (x0, y0) ∈ quadrant
  min : IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant (x0, y0)
  uniq : ∀ p ∈ quadrant, IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant p → p = (x0, y0)
  lt : y0 < x0

/-- Transfer matrix; `z` is the square of a bond. -/
def T (w z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![w, z; 1, 0]

/-- The matching polynomial of the ring (monomer weight `w`, dimer weight `t j ^ 2`). -/
def ringTrace {L : ℕ} (w : ℝ) (t : ZMod L → ℝ) : ℝ :=
  (((List.range L).map fun j : ℕ => T w (t (j : ZMod L) ^ 2)).prod).trace

/-- `det (w - i A)` of the ring (flux zero). -/
def D0 {L : ℕ} [NeZero L] (w : ℝ) (t : ZMod L → ℝ) : ℝ := ringTrace w t - 2 * ∏ j, t j

/-- The same with the sign of one bond flipped (flux pi); only this polynomial is used. -/
def Dpi {L : ℕ} [NeZero L] (w : ℝ) (t : ZMod L → ℝ) : ℝ := ringTrace w t + 2 * ∏ j, t j

/-- The period-two ring with bonds `x, y, x, y, ...`. -/
def pairRing (L : ℕ) (x y : ℝ) : ZMod L → ℝ := fun j => if j.val % 2 = 0 then x else y

/-- The larger root of `l ^ 2 - (w^2 + x^2 + y^2) l + x^2 y^2`. -/
noncomputable def lamP (w x y : ℝ) : ℝ :=
  (w ^ 2 + x ^ 2 + y ^ 2 + √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2)) / 2

/-- The smaller root. -/
noncomputable def lamM (w x y : ℝ) : ℝ := w ^ 2 + x ^ 2 + y ^ 2 - lamP w x y

/-- The square root of `4 (x y)^(2m) / Dpi` for the pair ring of length `4 m`. -/
noncomputable def pairA (m : ℕ) (w x y : ℝ) : ℝ := 2 * (x * y) ^ m / (lamP w x y ^ m + lamM w x y ^ m)

noncomputable def bondA {L : ℕ} (w : ℝ) (t : ZMod L → ℝ) (j : ZMod L) : ℝ :=
  pairA (L / 4) w (t j) (t (j + 1))

/-- The ratio (path without its first vertex) / (path), as a continued fraction. -/
noncomputable def cf (w : ℝ) : List ℝ → ℝ
  | [] => 1 / w
  | s :: l => 1 / (w + s * cf w l)

/-- Squared bonds of the path to the right of bond `c`, up to the antipodal bond. -/
def pathR {L : ℕ} (t : ZMod L → ℝ) (c : ZMod L) : List ℝ :=
  (List.range (L / 2 - 1)).map fun i : ℕ => t (c + ((i + 1 : ℕ) : ZMod L)) ^ 2

/-- Squared bonds of the path to the left of bond `c`. -/
def pathL {L : ℕ} (t : ZMod L → ℝ) (c : ZMod L) : List ℝ :=
  (List.range (L / 2 - 1)).map fun i : ℕ => t (c - ((i + 1 : ℕ) : ZMod L)) ^ 2

/-- The quantity that measures the distance from period two. -/
def Qsum {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ℝ :=
  ∑ c, t c ^ 2 * (t (c + 1) ^ 2 - t (c - 1) ^ 2) ^ 2

/-- Strong bonds (`S j`) and weak bonds alternate; strong ones lie in `[xl, xu]`, weak ones in `[0, y1]`. -/
structure Localised (xl xu y1 : ℝ) {L : ℕ} (S : ZMod L → Prop) (t : ZMod L → ℝ) : Prop where
  alt : ∀ j, S (j + 1) ↔ ¬ S j
  strong : ∀ j, S j → xl ≤ t j ∧ t j ≤ xu
  weak : ∀ j, ¬ S j → 0 ≤ t j ∧ t j ≤ y1

/-! ### Part 3: interfaces -/

/-- Part 1. -/
def DetFormula : Prop :=
  ∀ (L : ℕ) [NeZero L], 4 ≤ L → 4 ∣ L → ∀ (t : ZMod L → ℝ) (w : ℝ),
    ((w : ℂ) • (1 : Matrix (ZMod L) (ZMod L) ℂ) - Complex.I • (ringMatrix t).map Complex.ofReal).det
      = (D0 w t : ℂ)

/-- Part 2. -/
def SpectralFormula : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (D : ℝ → ℝ),
    (∀ w : ℝ, ((w : ℂ) • (1 : Matrix ι ι ℂ) - Complex.I • M.map Complex.ofReal).det = (D w : ℂ)) →
    (∀ w : ℝ, 0 < w → 0 < D w) ∧
    IntegrableOn (fun w => Real.log (D w / w ^ Fintype.card ι)) (Set.Ioi 0) ∧
    ∑ i, |hM.eigenvalues i| = 2 / Real.pi * ∫ w in Set.Ioi 0, Real.log (D w / w ^ Fintype.card ι)

/-- Part 3. -/
def BulkFormula : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    IntegrableOn (fun w => Real.log (lamP w x y / w ^ 2)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi 0, Real.log (lamP w x y / w ^ 2)) / Real.pi =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) / (2 * Real.pi)

/-- Part 4. -/
def PairFormula : Prop :=
  ∀ (L m : ℕ) [NeZero L], L = 4 * m → ∀ w x y : ℝ,
    D0 w (pairRing L x y) = (lamP w x y ^ m - lamM w x y ^ m) ^ 2 ∧
    Dpi w (pairRing L x y) = (lamP w x y ^ m + lamM w x y ^ m) ^ 2

/-- Part 5. The chessboard inequality, and its strict form. -/
def Chessboard : Prop :=
  ∀ (L : ℕ) [NeZero L], 4 ∣ L → ∀ w : ℝ, 0 < w → ∀ t : ZMod L → ℝ, (∀ j, 0 ≤ t j) →
    Real.log (Dpi w t) ≤ (∑ j, Real.log (Dpi w (pairRing L (t j) (t (j + 1))))) / L ∧
    ∀ Z : ℝ, (∀ j, t j ^ 2 ≤ Z) → Z ≤ w ^ 2 → ∀ c : ZMod L,
      Real.log (Dpi w t) ≤ (∑ j, Real.log (Dpi w (pairRing L (t j) (t (j + 1))))) / L
        - t c ^ 2 * (cf w (pathR t c) - cf w (pathL t c)) ^ 2 / 72

/-- Part 6. Minimisers of large rings are uniformly close to the alternating chain. -/
def Localisation : Prop :=
  ∀ (f : ℝ → ℝ) (x0 y0 : ℝ), Hyp f x0 y0 → ∀ ε : ℝ, 0 < ε →
    ∃ Lc : ℕ, ∀ (L : ℕ) [NeZero L], Lc ≤ L → 4 ∣ L → ∀ t : ZMod L → ℝ, IsRingMin f t →
      ∃ S : ZMod L → Prop, (∀ j, S (j + 1) ↔ ¬ S j) ∧
        (∀ j, S j → |t j - x0| ≤ ε) ∧ (∀ j, ¬ S j → |t j - y0| ≤ ε)

/-- Part 7. The quantitative form of the strictness. -/
def Gain : Prop :=
  ∀ xl xu : ℝ, 0 < xl → xl ≤ xu → ∃ L1 : ℕ, ∀ (L : ℕ) [NeZero L], L1 ≤ L → 4 ∣ L →
    ∀ (y1 : ℝ) (S : ZMod L → Prop) (t : ZMod L → ℝ), y1 ≤ xu → Localised xl xu y1 S t →
      ∀ w : ℝ, (L : ℝ) ^ 2 ≤ w → w ≤ (L : ℝ) ^ 2 + 1 →
        Qsum t / (256 * w ^ 6) ≤ ∑ c, t c ^ 2 * (cf w (pathR t c) - cf w (pathL t c)) ^ 2

/-- Part 8. The flux correction is exponentially small compared with `Qsum`. -/
def FluxError : Prop :=
  ∀ xl xu y1 : ℝ, 0 < xl → xl ≤ xu → 0 ≤ y1 → y1 < xl → y1 * xu < xl ^ 2 →
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ L2 : ℕ, ∀ (L : ℕ) [NeZero L], L2 ≤ L → 4 ∣ L →
      ∀ (S : ZMod L → Prop) (t : ZMod L → ℝ), Localised xl xu y1 S t → ∀ w : ℝ, 0 < w →
        (∀ j, 0 ≤ bondA w t j ∧ bondA w t j < 1) ∧
        (∑ j, -Real.log (1 - bondA w t j ^ 2)) / L
            + Real.log (1 - (∏ j, bondA w t j ^ 2) ^ ((L : ℝ)⁻¹))
          ≤ C * ρ ^ L * Qsum t / (w ^ 2 + xl ^ 2) ^ 2

end Ann

end

section

open Matrix

namespace Ann
namespace P1

/-- Path matrix: diagonal `w`, bond `a k` between `k` and `k + 1`. -/
def tri (w : ℂ) (a : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val = j.val then w else if j.val = i.val + 1 then a i.val
    else if i.val = j.val + 1 then a j.val else 0

/-- Ring matrix on `n` sites: the path matrix plus the two corner entries `a (n - 1)`. -/
def cyc (w : ℂ) (a : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val = j.val then w else if j.val = i.val + 1 then a i.val
    else if i.val = j.val + 1 then a j.val
    else if (i.val = 0 ∧ j.val = n - 1) ∨ (j.val = 0 ∧ i.val = n - 1) then a (n - 1) else 0

lemma tri_shift (w : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    (tri w a (n + 1)).submatrix Fin.succ Fin.succ = tri w (fun k => a (k + 1)) n := by
  ext i j
  simp [tri]

lemma det_tri_rec (w : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    (tri w a (n + 2)).det = w * (tri w (fun k => a (k + 1)) (n + 1)).det
      - a 0 ^ 2 * (tri w (fun k => a (k + 1 + 1)) n).det := by
  have h1 : ((tri w a (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det
      = a 0 * (tri w (fun k => a (k + 1 + 1)) n).det := by
    have hsub : ((tri w a (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
        Fin.succ Fin.succ = tri w (fun k => a (k + 1 + 1)) n := by
      ext i j
      simp [tri]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
      Fin.succAbove_zero, hsub]
    · simp [tri]
    · intro i _
      simp [tri]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succAbove_zero, tri_shift, h1]
  · simp [tri]; ring
  · intro j _
    simp [tri]

lemma det_cyc (w : ℂ) (a : ℕ → ℂ) (N : ℕ) (hN : Even N) :
    (cyc w a (N + 4)).det = w * (tri w (fun k => a (k + 1)) (N + 3)).det
      - a 0 ^ 2 * (tri w (fun k => a (k + 1 + 1)) (N + 2)).det
      - a (N + 3) ^ 2 * (tri w (fun k => a (k + 1)) (N + 2)).det
      - 2 * ∏ k ∈ Finset.range (N + 4), a k := by
  set P := ∏ i ∈ Finset.range (N + 2), a (i + 1) with hP
  have hprod : ∏ k ∈ Finset.range (N + 4), a k = a 0 * P * a (N + 3) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hP]
    ring
  have h0 : (cyc w a (N + 4)).submatrix Fin.succ (Fin.succAbove 0)
      = tri w (fun k => a (k + 1)) (N + 3) := by
    ext i j
    simp [cyc, tri]
  have h1 : ((cyc w a (N + 4)).submatrix Fin.succ (Fin.succAbove 1)).det
      = a 0 * (tri w (fun k => a (k + 1 + 1)) (N + 2)).det + a (N + 3) * P := by
    set B := (cyc w a (N + 4)).submatrix Fin.succ (Fin.succAbove 1) with hB
    have hfirst : B.submatrix (Fin.succAbove 0) Fin.succ = tri w (fun k => a (k + 1 + 1)) (N + 2) := by
      ext i j
      have := i.isLt
      have := j.isLt
      simp [hB, cyc, tri]
    have hlast : (B.submatrix (Fin.succAbove (Fin.last (N + 2))) Fin.succ).det = P := by
      have happ : ∀ i j : Fin (N + 2), B.submatrix (Fin.succAbove (Fin.last (N + 2))) Fin.succ i j
          = cyc w a (N + 4) i.castSucc.succ j.succ.succ := by
        intro i j
        simp [hB]
      rw [Matrix.det_of_isLowerTriangular]
      · rw [hP, ← Fin.prod_univ_eq_prod_range (fun i => a (i + 1))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [happ]
        simp [cyc]
      · intro i j hij
        have hij' : i.val < j.val := hij
        have := j.isLt
        rw [happ]
        simp only [cyc, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hr0 : B 0 0 = a 0 := by simp [hB, cyc]
    have hrl : B (Fin.last (N + 1)).succ 0 = a (N + 3) := by simp [hB, cyc]
    have hmid : ∀ i : Fin (N + 1), B i.castSucc.succ 0 = 0 := by
      intro i
      have := i.isLt
      simp [hB, cyc]
      omega
    have hs : (-1 : ℂ) ^ (N + 2) = 1 := (hN.add (by decide)).neg_one_pow
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_eq_zero,
      zero_add, Fin.succ_last, hfirst, hlast]
    · rw [Fin.succ_last] at hrl
      simp only [hr0, hrl, Fin.val_zero, Fin.val_last, pow_zero, one_mul, hs]
    · intro i _
      rw [hmid]
      ring
  have h2 : ((cyc w a (N + 4)).submatrix Fin.succ (Fin.succAbove (Fin.last (N + 3)))).det
      = a 0 * P + a (N + 3) * (tri w (fun k => a (k + 1)) (N + 2)).det := by
    set D := (cyc w a (N + 4)).submatrix Fin.succ (Fin.succAbove (Fin.last (N + 3))) with hD
    have happ : ∀ (i j : Fin (N + 3)), D i j = cyc w a (N + 4) i.succ j.castSucc := by
      intro i j
      simp [hD]
    have hfirst : (D.submatrix (Fin.succAbove 0) Fin.succ).det = P := by
      have happ' : ∀ i j : Fin (N + 2), D.submatrix (Fin.succAbove 0) Fin.succ i j
          = cyc w a (N + 4) i.succ.succ j.succ.castSucc := by
        intro i j
        simp [happ]
      rw [Matrix.det_of_isUpperTriangular]
      · rw [hP, ← Fin.prod_univ_eq_prod_range (fun i => a (i + 1))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [happ']
        simp only [cyc, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
      · intro i j hij
        have hij' : j.val < i.val := hij
        have := i.isLt
        rw [happ']
        simp only [cyc, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hlast : D.submatrix (Fin.succAbove (Fin.last (N + 2))) Fin.succ
        = tri w (fun k => a (k + 1)) (N + 2) := by
      ext i j
      have := i.isLt
      have := j.isLt
      simp only [Matrix.submatrix_apply, happ, Fin.succAbove_last, cyc, tri, Matrix.of_apply,
        Fin.val_succ, Fin.val_castSucc, Nat.add_right_cancel_iff]
      split_ifs <;> first | rfl | omega
    have hr0 : D 0 0 = a 0 := by simp [happ, cyc]
    have hrl : D (Fin.last (N + 1)).succ 0 = a (N + 3) := by simp [happ, cyc]
    have hmid : ∀ i : Fin (N + 1), D i.castSucc.succ 0 = 0 := by
      intro i
      have := i.isLt
      simp [happ, cyc]
      omega
    have hs : (-1 : ℂ) ^ (N + 2) = 1 := (hN.add (by decide)).neg_one_pow
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_eq_zero,
      zero_add, Fin.succ_last, hfirst, hlast]
    · rw [Fin.succ_last] at hrl
      simp only [hr0, hrl, Fin.val_zero, Fin.val_last, pow_zero, one_mul, hs]
    · intro i _
      rw [hmid]
      ring
  have hr00 : cyc w a (N + 4) 0 0 = w := by simp [cyc]
  have hr01 : cyc w a (N + 4) 0 1 = a 0 := by simp [cyc]
  have hr0l : cyc w a (N + 4) 0 (Fin.last (N + 1)).succ.succ = a (N + 3) := by simp [cyc]
  have hmid : ∀ j : Fin (N + 1), cyc w a (N + 4) 0 j.castSucc.succ.succ = 0 := by
    intro j
    have := j.isLt
    simp only [cyc, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs : (-1 : ℂ) ^ (N + 3) = -1 := (hN.add_odd (by decide)).neg_one_pow
  have hl : (Fin.last (N + 1)).succ.succ = Fin.last (N + 3) := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero, zero_add, Fin.succ_zero_eq_one, h0, h1, hr00, hr01, hr0l, hl, h2, hprod]
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_last, pow_zero, pow_one, hs]
    ring
  · intro j _
    rw [hmid]
    ring

/-- Product of transfer matrices. -/
def tm (w : ℂ) (l : List ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (l.map fun z => !![w, z; 1, 0]).prod

lemma tm_nil (w : ℂ) : tm w [] = 1 := by simp [tm]

lemma tm_cons (w z : ℂ) (l : List ℂ) : tm w (z :: l) = !![w, z; 1, 0] * tm w l := by
  simp [tm]

lemma tm_cons_00 (w z : ℂ) (l : List ℂ) : tm w (z :: l) 0 0 = w * tm w l 0 0 + z * tm w l 1 0 := by
  simp [tm_cons, Matrix.mul_apply, Fin.sum_univ_two]

lemma tm_cons_10 (w z : ℂ) (l : List ℂ) : tm w (z :: l) 1 0 = tm w l 0 0 := by
  simp [tm_cons, Matrix.mul_apply, Fin.sum_univ_two]

lemma tm_snoc_11 (w z : ℂ) (l : List ℂ) : tm w (l ++ [z]) 1 1 = z * tm w l 1 0 := by
  have h : tm w (l ++ [z]) = tm w l * !![w, z; 1, 0] := by simp [tm]
  rw [h]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma range_map_succ (f : ℕ → ℂ) (n : ℕ) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map fun k => f (k + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma tm_00 (w : ℂ) (n : ℕ) : ∀ a : ℕ → ℂ,
    tm w ((List.range n).map fun k => -(a k) ^ 2) 0 0 = (tri w a n).det := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    match n, ih with
    | 0, _ => simp [tm_nil]
    | 1, _ => simp [tm, tri]
    | n + 2, ih =>
      rw [det_tri_rec, range_map_succ, tm_cons_00,
        range_map_succ (fun k => -(a (k + 1)) ^ 2), tm_cons_10,
        ← range_map_succ (fun k => -(a (k + 1)) ^ 2),
        ih (n + 1) (by omega) (fun k => a (k + 1)), ih n (by omega) (fun k => a (k + 1 + 1))]
      ring

lemma trace_tm (w : ℂ) (a : ℕ → ℂ) (N : ℕ) :
    (tm w ((List.range (N + 4)).map fun k => -(a k) ^ 2)).trace
      = w * (tri w (fun k => a (k + 1)) (N + 3)).det
        - a 0 ^ 2 * (tri w (fun k => a (k + 1 + 1)) (N + 2)).det
        - a (N + 3) ^ 2 * (tri w (fun k => a (k + 1)) (N + 2)).det := by
  have h00 : tm w ((List.range (N + 4)).map fun k => -(a k) ^ 2) 0 0
      = (tri w a (N + 4)).det := tm_00 w (N + 4) a
  have h11 : tm w ((List.range (N + 4)).map fun k => -(a k) ^ 2) 1 1
      = -(a (N + 3)) ^ 2 * (tri w (fun k => a (k + 1)) (N + 2)).det := by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tm_snoc_11,
      range_map_succ (fun k => -(a k) ^ 2), tm_cons_10, tm_00 w (N + 2) (fun k => a (k + 1))]
  rw [Matrix.trace_fin_two, h00, h11, det_tri_rec w a (N + 2)]
  ring

lemma ringTrace_cast {L : ℕ} (w : ℝ) (t : ZMod L → ℝ) :
    (ringTrace w t : ℂ)
      = (tm (w : ℂ) ((List.range L).map fun k : ℕ => (t (k : ZMod L) : ℂ) ^ 2)).trace := by
  have key : ∀ l : List ℕ,
      (Complex.ofRealHom.mapMatrix ((l.map fun j : ℕ => T w (t (j : ZMod L) ^ 2)).prod))
        = tm (w : ℂ) (l.map fun k : ℕ => (t (k : ZMod L) : ℂ) ^ 2) := by
    intro l
    rw [map_list_prod, tm, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    ext p q
    fin_cases p <;> fin_cases q <;> simp [T]
  unfold ringTrace
  rw [← key]
  simp [Matrix.trace_fin_two]

end P1

theorem part1 : DetFormula := by
  intro L _ h4 hd t w
  obtain ⟨N, rfl⟩ : ∃ N, L = N + 4 := ⟨L - 4, by omega⟩
  have hN : Even N := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨2 * k - 2, by omega⟩
  set a : ℕ → ℂ := fun k => -Complex.I * (t (k : ZMod (N + 4)) : ℂ) with ha
  have hcast : ∀ i : ZMod (N + 4), ((ZMod.val i : ℕ) : ZMod (N + 4)) = i :=
    fun i => ZMod.natCast_zmod_val i
  have hM : (w : ℂ) • (1 : Matrix (ZMod (N + 4)) (ZMod (N + 4)) ℂ)
      - Complex.I • (ringMatrix t).map Complex.ofReal = P1.cyc (w : ℂ) a (N + 4) := by
    ext i j
    change Fin (N + 4) at i j
    have hi := i.isLt
    have hj := j.isLt
    have hv : ∀ k : Fin (N + 4), (t (k.val : ZMod (N + 4))) = t k := fun k =>
      congrArg t (Fin.cast_val_eq_self k)
    have hadd : ∀ k l : Fin (N + 4), (l = k + 1) ↔
        (l.val = k.val + 1 ∨ (k.val = N + 3 ∧ l.val = 0)) := by
      intro k l
      have hk := k.isLt
      have hl := l.isLt
      rw [Fin.ext_iff, Fin.val_add_one]
      split_ifs with h
      · rw [Fin.ext_iff, Fin.val_last] at h
        omega
      · rw [Fin.ext_iff, Fin.val_last] at h
        omega
    have hone : (1 : Matrix (ZMod (N + 4)) (ZMod (N + 4)) ℂ) i j = if i.val = j.val then 1 else 0 := by
      change (1 : Matrix (Fin (N + 4)) (Fin (N + 4)) ℂ) i j = _
      simp only [Matrix.one_apply, Fin.ext_iff]
    have hring : ringMatrix t i j
        = (if j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0) then t i else 0)
          + (if i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0) then t j else 0) := by
      have e : ringMatrix t i j = (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0) := rfl
      rw [e]
      congr 1
      · exact if_congr (hadd i j) rfl rfl
      · exact if_congr (hadd j i) rfl rfl
    change (w : ℂ) * (1 : Matrix (ZMod (N + 4)) (ZMod (N + 4)) ℂ) i j
      - Complex.I * ((ringMatrix t i j : ℝ) : ℂ) = P1.cyc (w : ℂ) a (N + 4) i j
    rw [hone, hring]
    simp only [P1.cyc, Matrix.of_apply, ha]
    have hN3 : N + 4 - 1 = N + 3 := by omega
    rw [hN3]
    by_cases h1 : i.val = j.val
    · have e1 : ¬ (j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0)) := by omega
      have e2 : ¬ (i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0)) := by omega
      simp only [if_pos h1, if_neg e1, if_neg e2]
      simp
    · by_cases h2 : j.val = i.val + 1
      · have e1 : j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0) := Or.inl h2
        have e2 : ¬ (i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0)) := by omega
        simp only [if_neg h1, if_pos h2, if_pos e1, if_neg e2, hv]
        simp
      · by_cases h3 : i.val = j.val + 1
        · have e1 : ¬ (j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0)) := by omega
          have e2 : i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0) := Or.inl h3
          simp only [if_neg h1, if_neg h2, if_pos h3, if_neg e1, if_pos e2, hv]
          simp
        · by_cases h4' : i.val = 0 ∧ j.val = N + 3
          · have e1 : ¬ (j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0)) := by omega
            have e2 : i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0) := Or.inr ⟨h4'.2, h4'.1⟩
            have hjv : t ((N + 3 : ℕ) : ZMod (N + 4)) = t j := by rw [← h4'.2]; exact hv j
            simp only [if_neg h1, if_neg h2, if_neg h3, if_pos (Or.inl h4' :
              (i.val = 0 ∧ j.val = N + 3) ∨ (j.val = 0 ∧ i.val = N + 3)), if_neg e1, if_pos e2, hjv]
            simp
          · by_cases h5 : j.val = 0 ∧ i.val = N + 3
            · have e1 : j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0) := Or.inr ⟨h5.2, h5.1⟩
              have e2 : ¬ (i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0)) := by omega
              have hiv : t ((N + 3 : ℕ) : ZMod (N + 4)) = t i := by rw [← h5.2]; exact hv i
              simp only [if_neg h1, if_neg h2, if_neg h3, if_pos (Or.inr h5 :
                (i.val = 0 ∧ j.val = N + 3) ∨ (j.val = 0 ∧ i.val = N + 3)), if_pos e1, if_neg e2, hiv]
              simp
            · have e1 : ¬ (j.val = i.val + 1 ∨ (i.val = N + 3 ∧ j.val = 0)) := by omega
              have e2 : ¬ (i.val = j.val + 1 ∨ (j.val = N + 3 ∧ i.val = 0)) := by omega
              have e3 : ¬ ((i.val = 0 ∧ j.val = N + 3) ∨ (j.val = 0 ∧ i.val = N + 3)) := by
                rintro (h | h)
                · exact h4' h
                · exact h5 h
              simp only [if_neg h1, if_neg h2, if_neg h3, if_neg e1, if_neg e2, if_neg e3]
              simp
  have hsq : (fun k : ℕ => (t (k : ZMod (N + 4)) : ℂ) ^ 2) = fun k => -(a k) ^ 2 := by
    funext k
    simp only [ha, mul_pow, neg_sq, Complex.I_sq]
    ring
  have hprod : ∏ k ∈ Finset.range (N + 4), a k = ((∏ j, t j : ℝ) : ℂ) := by
    have hI : (-Complex.I) ^ (N + 4) = 1 := by
      obtain ⟨k, hk⟩ := hd
      have h4I : (-Complex.I) ^ 4 = 1 := by
        rw [show (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
        ring
      rw [hk, pow_mul, h4I, one_pow]
    have ht : ∏ k ∈ Finset.range (N + 4), (t (k : ZMod (N + 4)) : ℂ) = ∏ j, (t j : ℂ) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => (t (k : ZMod (N + 4)) : ℂ)) (N + 4)]
      exact Finset.prod_congr rfl fun i _ =>
        congrArg (fun z => (t z : ℂ)) (Fin.cast_val_eq_self i)
    simp only [ha]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hI, one_mul, ht,
      Complex.ofReal_prod]
  have hdet := congrArg Matrix.det hM
  refine hdet.trans ?_
  change (P1.cyc (w : ℂ) a (N + 4)).det = _
  rw [P1.det_cyc (w : ℂ) a N hN, D0, Complex.ofReal_sub, Complex.ofReal_mul, P1.ringTrace_cast,
    hsq, P1.trace_tm, hprod, Complex.ofReal_ofNat]

end Ann

end

section

open MeasureTheory Filter Matrix Topology

namespace Ann.P2

/-- The integral of `log (1 + a^2 / w^2)` over `(0, ∞)`, with integrability. -/
theorem scalar_integral (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun w => Real.log (1 + a ^ 2 / w ^ 2)) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi 0, Real.log (1 + a ^ 2 / w ^ 2) = Real.pi * a := by
  rcases ha.eq_or_lt with h | ha
  · subst h
    simp
  set F : ℝ → ℝ := fun w =>
    w * Real.log (w ^ 2 + a ^ 2) - 2 * (w * Real.log w) + 2 * a * Real.arctan (w / a) with hF
  have hpos : ∀ w : ℝ, w ^ 2 + a ^ 2 ≠ 0 := fun w => by positivity
  have hcont : Continuous F := by
    have h1 : Continuous fun w : ℝ => Real.log (w ^ 2 + a ^ 2) :=
      Continuous.log (by fun_prop) hpos
    have h2 : Continuous fun w : ℝ => w * Real.log w := Real.continuous_mul_log
    have h3 : Continuous fun w : ℝ => Real.arctan (w / a) :=
      Real.continuous_arctan.comp (by fun_prop)
    exact ((continuous_id.mul h1).sub (continuous_const.mul h2)).add (continuous_const.mul h3)
  have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.log (1 + a ^ 2 / w ^ 2)) w := by
    intro w hw
    have hw0 : 0 < w := hw
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2 + a ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).add_const (a ^ 2)
    have h2 := (hasDerivAt_id w).mul (h1.log (hpos w))
    have h3 := (Real.hasDerivAt_mul_log hw0.ne').const_mul 2
    have h4 := (((hasDerivAt_id w).div_const a).arctan).const_mul (2 * a)
    have h5 := (h2.sub h3).add h4
    refine h5.congr_deriv ?_
    have e : 1 + a ^ 2 / w ^ 2 = (w ^ 2 + a ^ 2) / w ^ 2 := by
      field_simp
    rw [e, Real.log_div (hpos w) (by positivity), Real.log_pow]
    simp only [id_eq]
    have := hpos w
    have : a ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hnonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.log (1 + a ^ 2 / w ^ 2) := by
    intro w _
    apply Real.log_nonneg
    have : 0 ≤ a ^ 2 / w ^ 2 := by positivity
    linarith
  have hlim : Tendsto F atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun w : ℝ => w * Real.log (1 + a ^ 2 / w ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun w : ℝ => a ^ 2 / w) ?_ ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with w hw
        exact mul_nonneg hw.le (hnonneg w hw)
      · filter_upwards [eventually_gt_atTop 0] with w hw
        have h := Real.log_le_sub_one_of_pos (x := 1 + a ^ 2 / w ^ 2) (by positivity)
        have e : a ^ 2 / w = w * (a ^ 2 / w ^ 2) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) hw.le
      · exact tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun w : ℝ => Real.arctan (w / a)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.atTop_div_const ha)
    have h3 := h1.add (h2.const_mul (2 * a))
    have e : 0 + 2 * a * (Real.pi / 2) = Real.pi * a := by ring
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    have e' : 1 + a ^ 2 / w ^ 2 = (w ^ 2 + a ^ 2) / w ^ 2 := by
      field_simp
    simp only [hF]
    rw [e', Real.log_div (hpos w) (by positivity), Real.log_pow]
    push_cast
    ring
  have h0 : F 0 = 0 := by simp [hF]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hnonneg hlim, h0,
    sub_zero]

theorem det_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (w : ℂ) :
    (w • (1 : Matrix ι ι ℂ) - Complex.I • M.map Complex.ofReal).det
      = ∏ i, (w - Complex.I * (hM.eigenvalues i : ℂ)) := by
  have h1 : (M.map Complex.ofReal).charpoly
      = ∏ i, (Polynomial.X - Polynomial.C ((hM.eigenvalues i : ℝ) : ℂ)) := by
    have h := Matrix.charpoly_map M Complex.ofRealHom
    have e : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
    rw [e, h, hM.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have h2 : w • (1 : Matrix ι ι ℂ) - Complex.I • M.map Complex.ofReal
      = Complex.I • (Matrix.scalar ι (-Complex.I * w) - M.map Complex.ofReal) := by
    have e : Matrix.scalar ι (-Complex.I * w) = (-Complex.I * w) • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.smul_one_eq_diagonal]
      rfl
    rw [e, smul_sub, smul_smul]
    have : Complex.I * (-Complex.I * w) = w := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [this]
  rw [h2, Matrix.det_smul, ← Matrix.eval_charpoly, h1, Polynomial.eval_prod, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_sub, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul]

end Ann.P2

namespace Ann

theorem part2 : SpectralFormula := by
  intro ι _ _ M hM D hD
  have hprod : ∀ w : ℝ, (D w : ℂ) = ∏ i, ((w : ℂ) - Complex.I * (hM.eigenvalues i : ℂ)) := by
    intro w
    rw [← hD w, P2.det_eq_prod M hM]
  have hsq : ∀ w : ℝ, D w ^ 2 = ∏ i, (w ^ 2 + hM.eigenvalues i ^ 2) := by
    intro w
    have h := congrArg Complex.normSq (hprod w)
    rw [Complex.normSq_ofReal, map_prod] at h
    rw [sq, h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply]
    ring
  have hcont : Continuous D := by
    have e : D = fun w : ℝ => (∏ i, ((w : ℂ) - Complex.I * (hM.eigenvalues i : ℂ))).re := by
      funext w
      rw [← hprod w, Complex.ofReal_re]
    rw [e]
    fun_prop
  have hne : ∀ w : ℝ, 0 < w → D w ≠ 0 := by
    intro w hw h
    have h' := hsq w
    rw [h] at h'
    have : 0 < ∏ i, (w ^ 2 + hM.eigenvalues i ^ 2) :=
      Finset.prod_pos fun i _ => by positivity
    rw [← h'] at this
    simp at this
  have hlim : Tendsto (fun w : ℝ => D w / w ^ Fintype.card ι) atTop (𝓝 1) := by
    set g : ℝ → ℂ := fun u => ∏ i, (1 - Complex.I * (hM.eigenvalues i : ℂ) * (u : ℂ)) with hg
    have hgc : Continuous g := by
      rw [hg]
      fun_prop
    have h0 : g 0 = 1 := by simp [hg]
    have h1 : Tendsto (fun w : ℝ => (g w⁻¹).re) atTop (𝓝 1) := by
      have h := (Complex.continuous_re.comp hgc).tendsto 0
      simp only [Function.comp_def, h0, Complex.one_re] at h
      exact h.comp tendsto_inv_atTop_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have e : g w⁻¹ = ((D w / w ^ Fintype.card ι : ℝ) : ℂ) := by
      push_cast
      rw [hprod w, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
      simp only [hg]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      field_simp
    rw [e, Complex.ofReal_re]
  have hposD : ∀ w : ℝ, 0 < w → 0 < D w := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᶠ v in atTop, 0 < D v / v ^ Fintype.card ι :=
      hlim.eventually (eventually_gt_nhds one_pos)
    obtain ⟨W, hW, hWw⟩ := (h1.and (eventually_ge_atTop w)).exists
    have hW0 : 0 < W := lt_of_lt_of_le hw hWw
    have hDW : 0 < D W := (div_pos_iff_of_pos_right (pow_pos hW0 _)).1 hW
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hWw hcont.continuousOn ⟨hcon, hDW.le⟩
    exact hne c (lt_of_lt_of_le hw hc.1) hc0
  have hlog : ∀ w ∈ Set.Ioi (0 : ℝ), Real.log (D w / w ^ Fintype.card ι)
      = (1 / 2) * ∑ i, Real.log (1 + |hM.eigenvalues i| ^ 2 / w ^ 2) := by
    intro w hw
    have hw0 : 0 < w := hw
    have h1 : (D w / w ^ Fintype.card ι) ^ 2
        = ∏ i, (1 + |hM.eigenvalues i| ^ 2 / w ^ 2) := by
      rw [div_pow, hsq w, ← pow_mul, mul_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sq_abs]
      field_simp
    have h2 := congrArg Real.log h1
    rw [Real.log_pow, Real.log_prod (fun i _ => by positivity)] at h2
    rw [← h2]
    push_cast
    ring
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun w => Real.log (1 + |hM.eigenvalues i| ^ 2 / w ^ 2)) (volume.restrict (Set.Ioi 0)) :=
    fun i _ => (P2.scalar_integral _ (abs_nonneg _)).1
  refine ⟨hposD, ?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ (fun w hw => (hlog w hw).symm) measurableSet_Ioi
    exact (integrable_finsetSum _ hint).const_mul _
  · rw [setIntegral_congr_fun measurableSet_Ioi hlog, integral_const_mul,
      integral_finsetSum _ hint,
      Finset.sum_congr rfl fun i _ => (P2.scalar_integral _ (abs_nonneg (hM.eigenvalues i))).2,
      ← Finset.mul_sum]
    have := Real.pi_ne_zero
    field_simp

end Ann

end

section

open MeasureTheory Filter Matrix

namespace Ann.P2

/-- Jensen for a linear factor: the average of `log (w^2 + r(θ)^2)` is `log lamP`. -/
theorem angle_integral (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 + √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) ^ 2 / w ^ 2)
      = 2 * Real.pi * Real.log (lamP w x y / w ^ 2) := by
  set S : ℝ := w ^ 2 + x ^ 2 + y ^ 2 with hS
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have h2 : 2 * (x * y) ≤ S := by nlinarith [sq_nonneg (x - y), sq_nonneg w]
  have hS0 : 0 < S := by positivity
  have hdisc : 0 ≤ S ^ 2 - 4 * (x * y) ^ 2 := by nlinarith
  set s : ℝ := √(S ^ 2 - 4 * (x * y) ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = S ^ 2 - 4 * (x * y) ^ 2 := Real.sq_sqrt hdisc
  have hsS : s ≤ S := by
    rw [hs, Real.sqrt_le_left hS0.le]
    nlinarith [sq_nonneg (x * y)]
  have hP : lamP w x y = (S + s) / 2 := rfl
  have hP0 : 0 < lamP w x y := by rw [hP]; linarith
  set a : ℝ := √((S + s) / 2) with ha
  set b : ℝ := √((S - s) / 2) with hb
  have ha2 : a ^ 2 = (S + s) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (S - s) / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a * b = x * y := by
    have h : (a * b) ^ 2 = (x * y) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      linear_combination (-1 / 4 : ℝ) * hss
    exact (pow_left_inj₀ (mul_nonneg ha0.le hb0) hxy two_ne_zero).1 h
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have havg : Real.circleAverage (fun z : ℂ => Real.log ‖z - 0‖) (a : ℂ) b = Real.log a := by
    rcases hb0.eq_or_lt with h | h
    · rw [← h, Real.circleAverage_zero, sub_zero, Complex.norm_of_nonneg ha0.le]
    · rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog h.ne', sub_zero,
        Complex.norm_of_nonneg ha0.le]
      have h1 : 1 ≤ b⁻¹ * a := by
        rw [inv_mul_eq_div, one_le_div h]
        exact hba
      rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (le_trans zero_le_one h1)]),
        Real.log_mul (inv_ne_zero h.ne') ha0.ne', Real.log_inv]
      ring
  have hr : ∀ θ : ℝ, 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ := by
    intro θ
    nlinarith [sq_nonneg (x - y), Real.neg_one_le_cos θ,
      mul_nonneg hxy (by linarith [Real.neg_one_le_cos θ] : 0 ≤ 1 + Real.cos θ)]
  have hpt : ∀ θ : ℝ, Real.log (1 + √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) ^ 2 / w ^ 2)
      = 2 * Real.log ‖circleMap (a : ℂ) b θ - 0‖ - Real.log (w ^ 2) := by
    intro θ
    have hn : ‖circleMap (a : ℂ) b θ‖ ^ 2 = w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [circleMap, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      linear_combination ha2 + hb2 + (2 * Real.cos θ) * hab + b ^ 2 * Real.sin_sq_add_cos_sq θ
    have hpos : 0 < w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) := by
      have := hr θ
      positivity
    have e : 1 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) / w ^ 2
        = (w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) / w ^ 2 := by
      field_simp
    have h2log : 2 * Real.log ‖circleMap (a : ℂ) b θ‖
        = Real.log (‖circleMap (a : ℂ) b θ‖ ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [Real.sq_sqrt (hr θ), sub_zero, h2log, hn, e, Real.log_div hpos.ne' (by positivity)]
  have hci : IntervalIntegrable (fun θ => Real.log ‖circleMap (a : ℂ) b θ - 0‖) volume 0
      (2 * Real.pi) := circleIntegrable_log_norm_sub_const (a := 0) (c := (a : ℂ)) b
  have hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap (a : ℂ) b θ - 0‖
      = 2 * Real.pi * Real.log a := by
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    rw [← havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hla : 2 * Real.log a = Real.log (lamP w x y) := by
    rw [hP, ← ha2, Real.log_pow]
    norm_num
  simp only [hpt]
  rw [intervalIntegral.integral_sub (hci.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hI, intervalIntegral.integral_const,
    Real.log_div hP0.ne' (by positivity), ← hla, smul_eq_mul]
  ring

end Ann.P2

namespace Ann

theorem part3 : BulkFormula := by
  intro x y hx hy
  set G : ℝ → ℝ → ℝ := fun w θ =>
    Real.log (1 + √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) ^ 2 / w ^ 2) with hG
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  have hrle : ∀ θ : ℝ, √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) ≤ x + y := by
    intro θ
    rw [Real.sqrt_le_left hxy]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_nonneg hx hy)]
  have hprod : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.log (1 + (x + y) ^ 2 / p.1 ^ 2) * 1)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :=
      Integrable.mul_prod (P2.scalar_integral _ hxy).1 (integrable_const (1 : ℝ))
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      simp only [hG, Function.uncurry_def]
      fun_prop
    · have h1 : 0 ≤ √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos p.2) ^ 2 / p.1 ^ 2 := by positivity
      have h2 : √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos p.2) ^ 2 / p.1 ^ 2
          ≤ (x + y) ^ 2 / p.1 ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrle p.2) 2
      simp only [hG, Function.uncurry_def, mul_one]
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by linarith) (by linarith)
  have hinner : ∀ w ∈ Set.Ioi (0 : ℝ), ∫ θ in Set.Ioc 0 (2 * Real.pi), G w θ
      = 2 * Real.pi * Real.log (lamP w x y / w ^ 2) := by
    intro w hw
    rw [← intervalIntegral.integral_of_le h2pi]
    exact P2.angle_integral x y w hx hy hw
  have houter : ∀ θ : ℝ, ∫ w in Set.Ioi 0, G w θ
      = Real.pi * √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) :=
    fun θ => (P2.scalar_integral _ (Real.sqrt_nonneg _)).2
  have hint : IntegrableOn (fun w => Real.log (lamP w x y / w ^ 2)) (Set.Ioi 0) := by
    have h1 := (hprod.integral_prod_left).const_mul (2 * Real.pi)⁻¹
    refine IntegrableOn.congr_fun h1 (fun w hw => ?_) measurableSet_Ioi
    simp only [Function.uncurry_apply_pair]
    rw [hinner w hw, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  refine ⟨hint, ?_⟩
  have hswap := integral_integral_swap hprod
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul] at hswap
  simp only [houter] at hswap
  rw [integral_const_mul, ← intervalIntegral.integral_of_le h2pi] at hswap
  rw [div_eq_div_iff Real.pi_ne_zero Real.two_pi_pos.ne']
  linear_combination hswap

end Ann

end

section

open Matrix

namespace Ann
namespace P1

lemma disc_nonneg (w x y : ℝ) : 0 ≤ (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg w, sq_nonneg x, sq_nonneg y,
    mul_nonneg (sq_nonneg w) (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg (w ^ 2)]

lemma lam_add (w x y : ℝ) : lamP w x y + lamM w x y = w ^ 2 + x ^ 2 + y ^ 2 := by
  unfold lamM; ring

lemma lam_mul (w x y : ℝ) : lamP w x y * lamM w x y = (x * y) ^ 2 := by
  have h := Real.sq_sqrt (disc_nonneg w x y)
  unfold lamM lamP
  linear_combination (-1 / 4 : ℝ) * h

lemma T_mul_sq (w u v : ℝ) :
    (T w u * T w v) * (T w u * T w v)
      = (w ^ 2 + u + v) • (T w u * T w v) - (u * v) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma trace_pow_pair (w x y : ℝ) (n : ℕ) :
    ((T w (x ^ 2) * T w (y ^ 2)) ^ n).trace = lamP w x y ^ n + lamM w x y ^ n := by
  set M := T w (x ^ 2) * T w (y ^ 2) with hM
  set a := lamP w x y with ha
  set b := lamM w x y with hb
  have hs : a + b = w ^ 2 + x ^ 2 + y ^ 2 := lam_add w x y
  have hp : a * b = x ^ 2 * y ^ 2 := by rw [ha, hb, lam_mul]; ring
  have hsq : M * M = (a + b) • M - (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hs, hp]; exact T_mul_sq w (x ^ 2) (y ^ 2)
  have key : ∀ k : ℕ, (M ^ k).trace = a ^ k + b ^ k ∧ (M ^ (k + 1)).trace = a ^ (k + 1) + b ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Matrix.trace_one]; norm_num
      · rw [zero_add, pow_one, pow_one, pow_one, hs, hM]
        simp [T, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : M ^ (k + 1 + 1) = (a + b) • M ^ (k + 1) - (a * b) • M ^ k := by
        rw [pow_succ, pow_succ, mul_assoc, hsq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
      rw [h2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ih.1, ih.2]
      simp only [smul_eq_mul]
      ring
  exact (key n).1

lemma list_prod_pair (A B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    ((List.range (2 * k)).map fun j => if j % 2 = 0 then A else B).prod = (A * B) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    rw [e, List.range_succ, List.range_succ]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ih, h0, h1, mul_one]
    rw [pow_succ, mul_assoc]
    simp

lemma finset_prod_pair (x y : ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range (2 * k), if j % 2 = 0 then x else y) = (x * y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    rw [e, Finset.prod_range_succ, Finset.prod_range_succ, ih, if_pos h0, if_neg (by omega), pow_succ]
    ring

end P1

theorem part4 : PairFormula := by
  intro L m _ hL w x y
  have htr : ringTrace w (pairRing L x y) = lamP w x y ^ (2 * m) + lamM w x y ^ (2 * m) := by
    have hlist : (List.range L).map (fun j : ℕ => T w (pairRing L x y (j : ZMod L) ^ 2))
        = (List.range (2 * (2 * m))).map (fun j => if j % 2 = 0 then T w (x ^ 2) else T w (y ^ 2)) := by
      have e : 2 * (2 * m) = L := by omega
      rw [e]
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [pairRing, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
      split_ifs <;> rfl
    unfold ringTrace
    rw [hlist, P1.list_prod_pair, P1.trace_pow_pair]
  have hprod : ∏ j, pairRing L x y j = (x * y) ^ (2 * m) := by
    have e : 2 * (2 * m) = L := by omega
    rw [← P1.finset_prod_pair x y (2 * m), e]
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
    exact Fin.prod_univ_eq_prod_range (fun j => if j % 2 = 0 then x else y) (n + 1)
  have hxy : (x * y) ^ (2 * m) = lamP w x y ^ m * lamM w x y ^ m := by
    rw [← mul_pow, P1.lam_mul, pow_mul]
  unfold D0 Dpi
  rw [htr, hprod, hxy, two_mul m, pow_add, pow_add]
  constructor <;> ring

end Ann

end

section

open Matrix

namespace Ann
namespace P5

/-! Lists of bonds and transfer matrices -/

def J (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![w, 1; 1, 0]

def D (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, z]

def M (w : ℝ) (l : List ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (l.map fun b => T w (b ^ 2)).prod

def H (w : ℝ) (l : List ℝ) : Matrix (Fin 2) (Fin 2) ℝ := M w l * J w

def DL (w : ℝ) (l : List ℝ) : ℝ := (M w l).trace + 2 * l.prod

lemma M_nil (w : ℝ) : M w [] = 1 := rfl

lemma M_cons (w b : ℝ) (l : List ℝ) : M w (b :: l) = T w (b ^ 2) * M w l := by
  simp [M]

lemma M_append (w : ℝ) (l k : List ℝ) : M w (l ++ k) = M w l * M w k := by
  simp [M]

lemma T_eq (w z : ℝ) : T w z = J w * D z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, J, D, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_transpose (w : ℝ) : (J w)ᵀ = J w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

lemma D_transpose (z : ℝ) : (D z)ᵀ = D z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

lemma H_cons (w b : ℝ) (l : List ℝ) : H w (b :: l) = T w (b ^ 2) * H w l := by
  simp only [H, M_cons, Matrix.mul_assoc]

lemma H_reverse (w : ℝ) (l : List ℝ) : H w l.reverse = (H w l)ᵀ := by
  induction l with
  | nil => simp [H, M_nil, J_transpose]
  | cons b l ih =>
    have h1 : H w (b :: l).reverse = H w l.reverse * D (b ^ 2) * J w := by
      simp only [H, List.reverse_cons, M_append, M_cons, M_nil, Matrix.mul_one]
      rw [T_eq]
      simp only [Matrix.mul_assoc]
    rw [h1, ih, H_cons, Matrix.transpose_mul, T_eq, Matrix.transpose_mul, J_transpose,
      D_transpose, Matrix.mul_assoc]

lemma trace_cut (w a b : ℝ) (X Y : List ℝ) :
    (M w (a :: (X ++ b :: Y.reverse))).trace
      = H w X 0 0 * H w Y 0 0 + b ^ 2 * (H w X 0 1 * H w Y 0 1)
        + a ^ 2 * (H w X 1 0 * H w Y 1 0) + a ^ 2 * b ^ 2 * (H w X 1 1 * H w Y 1 1) := by
  have h1 : M w (a :: (X ++ b :: Y.reverse))
      = J w * (D (a ^ 2) * H w X * D (b ^ 2) * M w Y.reverse) := by
    simp only [H, M_cons, M_append, T_eq, Matrix.mul_assoc]
  have h2 : D (a ^ 2) * H w X * D (b ^ 2) * M w Y.reverse * J w
      = D (a ^ 2) * H w X * D (b ^ 2) * (H w Y)ᵀ := by
    rw [← H_reverse, Matrix.mul_assoc]
    rfl
  rw [h1, Matrix.trace_mul_comm, h2]
  have e : ∀ A K : Matrix (Fin 2) (Fin 2) ℝ, (D (a ^ 2) * A * D (b ^ 2) * Kᵀ).trace
      = A 0 0 * K 0 0 + b ^ 2 * (A 0 1 * K 0 1) + a ^ 2 * (A 1 0 * K 1 0)
        + a ^ 2 * b ^ 2 * (A 1 1 * K 1 1) := by
    intro A K
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, D, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  exact e _ _

structure Good (w : ℝ) (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  p01 : 0 ≤ A 0 1
  p10 : 0 ≤ A 1 0
  p11 : 0 ≤ A 1 1
  b10 : w * A 1 0 ≤ A 0 0
  b01 : w * A 0 1 ≤ A 0 0
  b11 : w * A 1 1 ≤ A 1 0
  low : w ^ (n + 1) ≤ A 0 0

lemma H_good (w : ℝ) (hw : 0 < w) (l : List ℝ) : Good w l.length (H w l) := by
  induction l with
  | nil =>
    have h : H w [] = J w := by simp [H, M_nil]
    rw [h]
    constructor <;> simp [J]
  | cons b l ih =>
    have e00 : H w (b :: l) 0 0 = w * H w l 0 0 + b ^ 2 * H w l 1 0 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have e01 : H w (b :: l) 0 1 = w * H w l 0 1 + b ^ 2 * H w l 1 1 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : H w (b :: l) 1 0 = H w l 0 0 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have e11 : H w (b :: l) 1 1 = H w l 0 1 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have p00 : 0 ≤ H w l 0 0 := le_trans (pow_nonneg hw.le _) ih.low
    have hb : 0 ≤ b ^ 2 := sq_nonneg b
    have q1 : 0 ≤ b ^ 2 * H w l 1 0 := mul_nonneg hb ih.p10
    constructor
    · rw [e01]; exact add_nonneg (mul_nonneg hw.le ih.p01) (mul_nonneg hb ih.p11)
    · rw [e10]; exact p00
    · rw [e11]; exact ih.p01
    · rw [e10, e00]; linarith
    · rw [e01, e00]
      have h1 := mul_le_mul_of_nonneg_left ih.b01 hw.le
      have h2 := mul_le_mul_of_nonneg_left ih.b11 hb
      nlinarith
    · rw [e11, e10]; exact ih.b01
    · rw [e00, List.length_cons, pow_succ']
      have h1 := mul_le_mul_of_nonneg_left ih.low hw.le
      linarith

lemma trace_M_pos (w : ℝ) (hw : 0 < w) (l : List ℝ) : 0 < (M w l).trace := by
  have key : ∀ l : List ℝ, 0 < M w l 0 0 ∧ 0 ≤ M w l 1 0 ∧ 0 ≤ M w l 0 1 ∧ 0 ≤ M w l 1 1 := by
    intro l
    induction l with
    | nil => simp [M_nil]
    | cons b l ih =>
      obtain ⟨h00, h10, h01, h11⟩ := ih
      have hb : 0 ≤ b ^ 2 := sq_nonneg b
      have e : ∀ j, M w (b :: l) 0 j = w * M w l 0 j + b ^ 2 * M w l 1 j := by
        intro j; rw [M_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
      have f : ∀ j, M w (b :: l) 1 j = M w l 0 j := by
        intro j; rw [M_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e, e, f, f]
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos hw h00) (mul_nonneg hb h10), h00.le,
        add_nonneg (mul_nonneg hw.le h01) (mul_nonneg hb h11), h01⟩
  obtain ⟨h00, -, -, h11⟩ := key l
  rw [Matrix.trace_fin_two]
  linarith

lemma DL_pos (w : ℝ) (hw : 0 < w) (l : List ℝ) (hl : ∀ b ∈ l, 0 ≤ b) : 0 < DL w l := by
  have h1 := trace_M_pos w hw l
  have h2 : 0 ≤ l.prod := List.prod_nonneg hl
  unfold DL
  linarith

lemma DL_rotate (w : ℝ) (l : List ℝ) (k : ℕ) : DL w (l.rotate k) = DL w l := by
  unfold DL
  rw [(List.rotate_perm l k).prod_eq, List.rotate_eq_drop_append_take_mod, M_append,
    Matrix.trace_mul_comm, ← M_append, List.take_append_drop]

/-! Cauchy-Schwarz with one minor kept -/

lemma cs5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ^ 2 + (a0 * b1 - a1 * b0) ^ 2
      ≤ (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4)
        * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4) := by
  nlinarith [sq_nonneg (a0 * b2 - a2 * b0), sq_nonneg (a0 * b3 - a3 * b0),
    sq_nonneg (a0 * b4 - a4 * b0), sq_nonneg (a1 * b2 - a2 * b1),
    sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a1 * b4 - a4 * b1),
    sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a2 * b4 - a4 * b2),
    sq_nonneg (a3 * b4 - a4 * b3)]

lemma cut_cs (w a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : List ℝ) :
    DL w (a :: (X ++ b :: Y.reverse)) ^ 2
        + (H w X 0 0 * (a * H w Y 1 0) - a * H w X 1 0 * H w Y 0 0) ^ 2
      ≤ DL w (a :: (X ++ b :: X.reverse)) * DL w (a :: (Y ++ b :: Y.reverse)) := by
  have hs : √(2 * a * b) * √(2 * a * b) = 2 * a * b :=
    Real.mul_self_sqrt (mul_nonneg (mul_nonneg zero_le_two ha) hb)
  have key : ∀ U V : List ℝ, DL w (a :: (U ++ b :: V.reverse))
      = H w U 0 0 * H w V 0 0 + (a * H w U 1 0) * (a * H w V 1 0)
        + (b * H w U 0 1) * (b * H w V 0 1) + (a * b * H w U 1 1) * (a * b * H w V 1 1)
        + (√(2 * a * b) * U.prod) * (√(2 * a * b) * V.prod) := by
    intro U V
    have e : (√(2 * a * b) * U.prod) * (√(2 * a * b) * V.prod)
        = 2 * a * b * U.prod * V.prod := by
      linear_combination (U.prod * V.prod) * hs
    rw [e]
    unfold DL
    rw [trace_cut]
    simp only [List.prod_cons, List.prod_append, List.prod_reverse]
    ring
  rw [key X Y, key X X, key Y Y]
  exact cs5 _ _ _ _ _ _ _ _ _ _

lemma norm_bound (w a b : ℝ) (hw : 0 < w) (ha : 0 ≤ a) (haw : a ≤ w) (hb : 0 ≤ b) (hbw : b ≤ w)
    (X : List ℝ) (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ w) :
    DL w (a :: (X ++ b :: X.reverse)) ≤ 6 * H w X 0 0 ^ 2 := by
  have g := H_good w hw X
  have p00 : 0 ≤ H w X 0 0 := le_trans (pow_nonneg hw.le _) g.low
  have pr : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x ∧ x ≤ w) → l.prod ≤ w ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have hx := h x (by simp)
      have hl : ∀ y ∈ l, 0 ≤ y ∧ y ≤ w := fun y hy => h y (by simp [hy])
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact mul_le_mul hx.2 (ih hl) (List.prod_nonneg fun y hy => (hl y hy).1) hw.le
  have p0 : 0 ≤ X.prod := List.prod_nonneg fun y hy => (hX y hy).1
  have c1 : a * H w X 1 0 ≤ H w X 0 0 :=
    le_trans (mul_le_mul_of_nonneg_right haw g.p10) g.b10
  have c2 : b * H w X 0 1 ≤ H w X 0 0 :=
    le_trans (mul_le_mul_of_nonneg_right hbw g.p01) g.b01
  have c3 : a * b * H w X 1 1 ≤ H w X 0 0 := by
    have h1 : a * b * H w X 1 1 ≤ w * w * H w X 1 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul haw hbw hb hw.le) g.p11
    have h2 := mul_le_mul_of_nonneg_left g.b11 hw.le
    have h3 := g.b10
    nlinarith
  have c4 : w * X.prod ≤ H w X 0 0 := by
    refine le_trans ?_ g.low
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pr X hX) hw.le
  have c5 : a * b * (X.prod * X.prod) ≤ H w X 0 0 ^ 2 := by
    have h1 : a * b * (X.prod * X.prod) ≤ w * w * (X.prod * X.prod) :=
      mul_le_mul_of_nonneg_right (mul_le_mul haw hbw hb hw.le) (mul_nonneg p0 p0)
    have h2 := pow_le_pow_left₀ (mul_nonneg hw.le p0) c4 2
    nlinarith
  have d1 := pow_le_pow_left₀ (mul_nonneg ha g.p10) c1 2
  have d2 := pow_le_pow_left₀ (mul_nonneg hb g.p01) c2 2
  have d3 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ha hb) g.p11) c3 2
  unfold DL
  rw [trace_cut]
  simp only [List.prod_cons, List.prod_append, List.prod_reverse]
  nlinarith

lemma cf_eq (w : ℝ) (hw : 0 < w) (X : List ℝ) :
    cf w (X.map fun b => b ^ 2) = H w X 1 0 / H w X 0 0 := by
  induction X with
  | nil => simp [cf, H, M_nil, J]
  | cons b X ih =>
    have e00 : H w (b :: X) 0 0 = w * H w X 0 0 + b ^ 2 * H w X 1 0 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : H w (b :: X) 1 0 = H w X 0 0 := by
      rw [H_cons]; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    have p00 : 0 < H w X 0 0 := lt_of_lt_of_le (pow_pos hw _) (H_good w hw X).low
    have p : 0 < w * H w X 0 0 + b ^ 2 * H w X 1 0 :=
      add_pos_of_pos_of_nonneg (mul_pos hw p00) (mul_nonneg (sq_nonneg b) (H_good w hw X).p10)
    rw [List.map_cons, cf, ih, e00, e10]
    field_simp

/-! Rings -/

section ring

variable {L : ℕ} [NeZero L]

def ringList (t : ZMod L → ℝ) : List ℝ := (List.range L).map fun j : ℕ => t (j : ZMod L)

lemma prod_ringList (t : ZMod L → ℝ) : (ringList t).prod = ∏ j, t j := by
  have h1 : ∀ (f : ℕ → ℝ) (k : ℕ), ((List.range k).map f).prod = ∏ i ∈ Finset.range k, f i := by
    intro f k
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.prod_range_succ, ih]
  unfold ringList
  rw [h1]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => t (i : ZMod (k + 1))) (k + 1)]
  exact Finset.prod_congr rfl fun j _ => congrArg t (ZMod.natCast_zmod_val (n := k + 1) j)

lemma Dpi_eq (w : ℝ) (t : ZMod L → ℝ) : Dpi w t = DL w (ringList t) := by
  unfold Dpi DL
  rw [prod_ringList]
  congr 1
  unfold ringTrace M ringList
  rw [List.map_map]
  rfl

lemma Dpi_pos (w : ℝ) (hw : 0 < w) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) : 0 < Dpi w t := by
  rw [Dpi_eq]
  refine DL_pos w hw _ fun b hb => ?_
  simp only [ringList, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb
  exact ht _

lemma Dpi_shift (w : ℝ) (t : ZMod L → ℝ) (c : ZMod L) :
    Dpi w (fun j => t (c + j)) = Dpi w t := by
  have h : ringList (fun j => t (c + j)) = (ringList t).rotate c.val := by
    refine List.ext_getElem (by simp [ringList]) fun k h1 h2 => ?_
    rw [List.getElem_rotate]
    simp only [ringList, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  rw [Dpi_eq, Dpi_eq, h, DL_rotate]

lemma pair_swap (w x y : ℝ) (h4 : 4 ∣ L) :
    Dpi w (pairRing L y x) = Dpi w (pairRing L x y) := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  have h2 : 2 ∣ L := dvd_trans (by norm_num) h4
  have h : pairRing L y x = fun j => pairRing L x y (1 + j) := by
    funext j
    have : Fact (1 < L) := ⟨by omega⟩
    have e : (1 + j).val % 2 = (1 + j.val) % 2 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ h2]
    unfold pairRing
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h0
    · have : (1 + j.val) % 2 = 1 := by omega
      simp [h0, this]
    · have : (1 + j.val) % 2 = 0 := by omega
      simp [h0, this]
  rw [h, Dpi_shift]

/-! Reflections -/

def reflL (u : ZMod L → ℝ) : ZMod L → ℝ := fun j => if j.val ≤ L / 2 then u j else u (-j)

def reflR (u : ZMod L → ℝ) : ZMod L → ℝ := fun j => if j.val ≤ L / 2 then u (-j) else u j

def Xl (u : ZMod L → ℝ) : List ℝ :=
  (List.range (L / 2 - 1)).map fun i : ℕ => u ((i + 1 : ℕ) : ZMod L)

def Yl (u : ZMod L → ℝ) : List ℝ :=
  (List.range (L / 2 - 1)).map fun i : ℕ => u (-((i + 1 : ℕ) : ZMod L))

lemma val_cast (k : ℕ) (hk : k < L) : ((k : ℕ) : ZMod L).val = k :=
  ZMod.val_natCast_of_lt hk

lemma neg_of_val_half (h4 : 4 ∣ L) (j : ZMod L) (hj : j.val = L / 2) : -j = j := by
  have h2 : L / 2 + L / 2 = L := by omega
  have h : j + j = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_add, hj, h2, ZMod.natCast_self]
  exact neg_eq_of_add_eq_zero_left h

lemma neg_val_of_ne (j : ZMod L) (hj : j.val ≠ 0) : (-j).val = L - j.val := by
  have h : j ≠ 0 := fun h => hj (by rw [h, ZMod.val_zero])
  rw [ZMod.neg_val, if_neg h]

lemma refl_vals (h4 : 4 ∣ L) (u : ZMod L → ℝ) (j : ZMod L) (hj : j.val ≤ L / 2) :
    reflL u j = u j ∧ reflL u (-j) = u j ∧ reflR u j = u (-j) ∧ reflR u (-j) = u (-j) := by
  have a : reflL u j = u j := if_pos hj
  have b : reflR u j = u (-j) := if_pos hj
  by_cases h0 : j.val = 0
  · have : j = 0 := (ZMod.val_eq_zero j).1 h0
    subst this
    rw [neg_zero] at b ⊢
    exact ⟨a, a, b, b⟩
  have hn := neg_val_of_ne j h0
  have hlt := ZMod.val_lt j
  by_cases hh : j.val = L / 2
  · have e := neg_of_val_half h4 j hh
    rw [e] at b ⊢
    exact ⟨a, a, b, b⟩
  have h : ¬ (-j).val ≤ L / 2 := by omega
  refine ⟨a, ?_, b, ?_⟩
  · show (if (-j).val ≤ L / 2 then u (-j) else u (- -j)) = u j
    rw [if_neg h, neg_neg]
  · show (if (-j).val ≤ L / 2 then u (- -j) else u (-j)) = u (-j)
    rw [if_neg h]

lemma ringList_split (h4 : 4 ∣ L) (u : ZMod L → ℝ) :
    ringList u = u 0 :: (Xl u ++ u ((L / 2 : ℕ) : ZMod L) :: (Yl u).reverse) := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  have hx : (Xl u).length = L / 2 - 1 := by simp [Xl]
  have hy : (Yl u).length = L / 2 - 1 := by simp [Yl]
  have hr : (ringList u).length = L := by simp [ringList]
  refine List.ext_getElem ?_ fun k h1 h2 => ?_
  · rw [hr, List.length_cons, List.length_append, List.length_cons, List.length_reverse, hx, hy]
    omega
  rw [hr] at h1
  have e : (ringList u)[k]'(by omega) = u (k : ZMod L) := by simp [ringList]
  rw [e]
  cases k with
  | zero => simp
  | succ k =>
    rw [List.getElem_cons_succ, List.getElem_append]
    split_ifs with h
    · simp [Xl]
    · rw [List.getElem_cons]
      split_ifs with h'
      · have : k + 1 = L / 2 := by omega
        rw [this]
      · rw [List.getElem_reverse]
        simp only [Yl, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        congr 1
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, ← ZMod.natCast_self L]
        congr 1
        omega

lemma refl_lists (h4 : 4 ∣ L) (u : ZMod L → ℝ) :
    Xl (reflL u) = Xl u ∧ Yl (reflL u) = Xl u ∧ Xl (reflR u) = Yl u ∧ Yl (reflR u) = Yl u := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  have key : ∀ i ∈ List.range (L / 2 - 1), ((i + 1 : ℕ) : ZMod L).val ≤ L / 2 := by
    intro i hi
    rw [List.mem_range] at hi
    rw [val_cast _ (by omega)]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.map_congr_left fun i hi => (refl_vals h4 u _ (key i hi)).1
  · exact List.map_congr_left fun i hi => (refl_vals h4 u _ (key i hi)).2.1
  · exact List.map_congr_left fun i hi => (refl_vals h4 u _ (key i hi)).2.2.1
  · exact List.map_congr_left fun i hi => (refl_vals h4 u _ (key i hi)).2.2.2

lemma Dpi_split (h4 : 4 ∣ L) (w : ℝ) (u : ZMod L → ℝ) :
    Dpi w u = DL w (u 0 :: (Xl u ++ u ((L / 2 : ℕ) : ZMod L) :: (Yl u).reverse)) := by
  rw [Dpi_eq, ringList_split h4]

lemma Dpi_refl (h4 : 4 ∣ L) (w : ℝ) (u : ZMod L → ℝ) :
    Dpi w (reflL u) = DL w (u 0 :: (Xl u ++ u ((L / 2 : ℕ) : ZMod L) :: (Xl u).reverse)) ∧
    Dpi w (reflR u) = DL w (u 0 :: (Yl u ++ u ((L / 2 : ℕ) : ZMod L) :: (Yl u).reverse)) := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  obtain ⟨a, b, c, d⟩ := refl_lists h4 u
  have v0 : (0 : ZMod L).val ≤ L / 2 := by simp
  have vn : ((L / 2 : ℕ) : ZMod L).val = L / 2 := val_cast _ (by omega)
  have z := refl_vals h4 u 0 v0
  have n := refl_vals h4 u _ vn.le
  have e := neg_of_val_half h4 _ vn
  constructor
  · rw [Dpi_split h4, a, b, z.1, n.1]
  · rw [Dpi_split h4, c, d, z.2.2.1, n.2.2.1, e, neg_zero]

lemma sum_refl (h4 : 4 ∣ L) (u : ZMod L → ℝ) (g : ℝ → ℝ → ℝ) (hg : ∀ x y, g x y = g y x) :
    (∑ j, g (reflL u j) (reflL u (j + 1))) + (∑ j, g (reflR u j) (reflR u (j + 1)))
      = 2 * ∑ j, g (u j) (u (j + 1)) := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  have h1 : ∀ j : ZMod L, g (reflL u j) (reflL u (j + 1)) + g (reflR u j) (reflR u (j + 1))
      = g (u j) (u (j + 1)) + g (u (-1 - j)) (u (-1 - j + 1)) := by
    intro j
    have e1 : -1 - j + 1 = -j := by ring
    have e2 : -1 - j = -(j + 1) := by ring
    rw [e1, e2]
    have hlt := ZMod.val_lt j
    by_cases h : j.val < L / 2
    · have hs : (j + 1).val = j.val + 1 := by
        have : Fact (1 < L) := ⟨by omega⟩
        rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
      have a := refl_vals h4 u j h.le
      have b := refl_vals h4 u (j + 1) (by omega)
      rw [a.1, a.2.2.1, b.1, b.2.2.1, hg (u (-j))]
    · have h0 : j.val ≠ 0 := by omega
      have hn := neg_val_of_ne j h0
      have a := refl_vals h4 u (-j) (by omega)
      rw [neg_neg] at a
      have b : (-(j + 1)).val ≤ L / 2 := by
        have e3 : -(j + 1) = ((L - 1 - j.val : ℕ) : ZMod L) := by
          apply neg_eq_of_add_eq_zero_right
          have s1 : j.val + 1 + (L - 1 - j.val) = L := by omega
          have s2 := congrArg (Nat.cast : ℕ → ZMod L) s1
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
            ZMod.natCast_self] at s2
          exact s2
        rw [e3, val_cast _ (by omega)]
        omega
      have c := refl_vals h4 u _ b
      rw [neg_neg] at c
      rw [a.2.1, a.2.2.2, c.2.1, c.2.2.2, hg (u (-j)), add_comm]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
    two_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft (-1 : ZMod L)) (fun j => g (u j) (u (j + 1)))

/-! Breaks -/

noncomputable def breaks (u : ZMod L → ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun j => u (j + 1) ≠ u (j - 1)

lemma mem_breaks (u : ZMod L → ℝ) (j : ZMod L) : j ∈ breaks u ↔ u (j + 1) ≠ u (j - 1) := by
  simp [breaks]

lemma even_breaks (v : ZMod L → ℝ) (hv : ∀ j, v (-j) = v j) (j : ZMod L) :
    (j ∈ breaks v → -j ∈ breaks v) ∧ (-j = j → j ∉ breaks v) := by
  have e1 : v (-j + 1) = v (j - 1) := by rw [← hv (j - 1)]; congr 1; ring
  have e2 : v (-j - 1) = v (j + 1) := by rw [← hv (j + 1)]; congr 1; ring
  constructor
  · rw [mem_breaks, mem_breaks, e1, e2]
    exact Ne.symm
  · intro h
    rw [h] at e1
    rw [mem_breaks, e1]
    exact fun h' => h' rfl

lemma refl_even (h4 : 4 ∣ L) (u : ZMod L → ℝ) :
    (∀ j, reflL u (-j) = reflL u j) ∧ (∀ j, reflR u (-j) = reflR u j) := by
  have key : ∀ v : ZMod L → ℝ, (∀ j : ZMod L, j.val ≤ L / 2 → v (-j) = v j) →
      ∀ j, v (-j) = v j := by
    intro v hv j
    by_cases h : j.val ≤ L / 2
    · exact hv j h
    · have hn := neg_val_of_ne j (by omega)
      have := hv (-j) (by omega)
      rw [neg_neg] at this
      exact this.symm
  constructor
  · refine key _ fun j hj => ?_
    have a := refl_vals h4 u j hj
    rw [a.1, a.2.1]
  · refine key _ fun j hj => ?_
    have a := refl_vals h4 u j hj
    rw [a.2.2.1, a.2.2.2]

lemma breaks_refl (h4 : 4 ∣ L) (u : ZMod L → ℝ) (h0 : (0 : ZMod L) ∈ breaks u) :
    (breaks (reflL u)).card + (breaks (reflR u)).card + 2 ≤ 2 * (breaks u).card := by
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  set A := (breaks u).filter fun j => 0 < j.val ∧ j.val < L / 2 with hA
  set C := (breaks u).filter fun j => L / 2 < j.val with hC
  have mid : ∀ j : ZMod L, 0 < j.val → j.val < L / 2 →
      (j ∈ breaks (reflL u) ↔ j ∈ breaks u) ∧ (j ∈ breaks (reflR u) ↔ -j ∈ breaks u) := by
    intro j hj0 hj
    have : Fact (1 < L) := ⟨by omega⟩
    have hs : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
    have hp : (j - 1).val = j.val - 1 := by
      rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
    have a := refl_vals h4 u (j + 1) (by omega)
    have b := refl_vals h4 u (j - 1) (by omega)
    constructor
    · rw [mem_breaks, mem_breaks, a.1, b.1]
    · have e1 : -j + 1 = -(j - 1) := by ring
      have e2 : -j - 1 = -(j + 1) := by ring
      rw [mem_breaks, mem_breaks, a.2.2.1, b.2.2.1, e1, e2]
      exact ne_comm
  have big : ∀ v : ZMod L → ℝ, (∀ j, v (-j) = v j) → ∀ j ∈ breaks v,
      (0 < j.val ∧ j.val < L / 2) ∨
        (L / 2 < j.val ∧ -j ∈ breaks v ∧ 0 < (-j).val ∧ (-j).val < L / 2) := by
    intro v hv j hj
    have z : j.val ≠ 0 := by
      intro z
      have : j = 0 := (ZMod.val_eq_zero j).1 z
      exact (even_breaks v hv j).2 (by rw [this, neg_zero]) hj
    have n : j.val ≠ L / 2 := fun n => (even_breaks v hv j).2 (neg_of_val_half h4 j n) hj
    by_cases h : j.val < L / 2
    · exact Or.inl ⟨by omega, h⟩
    · have hn := neg_val_of_ne j z
      have hlt := ZMod.val_lt j
      exact Or.inr ⟨by omega, (even_breaks v hv j).1 hj, by omega, by omega⟩
  have sL : breaks (reflL u) ⊆ A ∪ A.image Neg.neg := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_image]
    rcases big _ (refl_even h4 u).1 j hj with h | ⟨-, hm, h1, h2⟩
    · exact Or.inl (Finset.mem_filter.2 ⟨(mid j h.1 h.2).1.1 hj, h⟩)
    · exact Or.inr ⟨-j, Finset.mem_filter.2 ⟨(mid _ h1 h2).1.1 hm, h1, h2⟩, neg_neg j⟩
  have sR : breaks (reflR u) ⊆ C ∪ C.image Neg.neg := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_image]
    rcases big _ (refl_even h4 u).2 j hj with h | ⟨hb, hm, h1, h2⟩
    · have hn := neg_val_of_ne j (by omega)
      refine Or.inr ⟨-j, Finset.mem_filter.2 ⟨(mid j h.1 h.2).2.1 hj, by omega⟩, neg_neg j⟩
    · have := (mid _ h1 h2).2.1 hm
      rw [neg_neg] at this
      exact Or.inl (Finset.mem_filter.2 ⟨this, hb⟩)
  have cL : (breaks (reflL u)).card ≤ A.card + A.card :=
    le_trans (Finset.card_le_card sL)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
  have cR : (breaks (reflR u)).card ≤ C.card + C.card :=
    le_trans (Finset.card_le_card sR)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
  have dis : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro j ha hc
    rw [hA, Finset.mem_filter] at ha
    rw [hC, Finset.mem_filter] at hc
    omega
  have sub : insert 0 (A ∪ C) ⊆ breaks u :=
    Finset.insert_subset h0 (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have n0 : (0 : ZMod L) ∉ A ∪ C := by
    rw [Finset.mem_union, hA, hC, Finset.mem_filter, Finset.mem_filter, ZMod.val_zero]
    omega
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem n0, Finset.card_union_of_disjoint dis] at this
  omega

lemma no_breaks (u : ZMod L → ℝ) (h : ∀ j, j ∉ breaks u) : u = pairRing L (u 0) (u 1) := by
  have h2 : ∀ k : ℕ, u ((k + 2 : ℕ) : ZMod L) = u (k : ZMod L) := by
    intro k
    have := h ((k + 1 : ℕ) : ZMod L)
    rw [mem_breaks, not_not] at this
    have e1 : ((k + 2 : ℕ) : ZMod L) = ((k + 1 : ℕ) : ZMod L) + 1 := by push_cast; ring
    have e2 : (k : ZMod L) = ((k + 1 : ℕ) : ZMod L) - 1 := by push_cast; ring
    rw [e1, e2]
    exact this
  have h3 : ∀ k : ℕ, u (k : ZMod L) = if k % 2 = 0 then u 0 else u 1 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih _ =>
      rw [h2, ih, Nat.add_mod_right]
  funext j
  have := h3 j.val
  rw [ZMod.natCast_zmod_val] at this
  exact this

/-! The chessboard -/

lemma chess_a (h4 : 4 ∣ L) (w : ℝ) (hw : 0 < w) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) :
    Real.log (Dpi w t)
      ≤ (∑ j, Real.log (Dpi w (pairRing L (t j) (t (j + 1))))) / L := by
  classical
  have hL : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h4
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set g : ℝ → ℝ → ℝ := fun x y => Real.log (Dpi w (pairRing L x y)) with hg
  have gsym : ∀ x y, g x y = g y x := fun x y => by
    simp only [hg]; rw [pair_swap w x y h4]
  set Phi : (ZMod L → ℝ) → ℝ := fun s => Real.log (Dpi w s) - (∑ j, g (s j) (s (j + 1))) / L
    with hPhi
  set V : Finset ℝ := Finset.univ.image t with hV
  set S := Fintype.piFinset (fun _ : ZMod L => V) with hS
  have mem : ∀ s : ZMod L → ℝ, s ∈ S ↔ ∀ j, s j ∈ V := fun s => by rw [hS, Fintype.mem_piFinset]
  have nn : ∀ s ∈ S, ∀ j, 0 ≤ s j := by
    intro s hs j
    have := (mem s).1 hs j
    rw [hV, Finset.mem_image] at this
    obtain ⟨i, -, hi⟩ := this
    rw [← hi]
    exact ht i
  have tS : t ∈ S := (mem t).2 fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  suffices Phi t ≤ 0 by
    simp only [hPhi] at this
    simp only [hg] at this
    linarith
  obtain ⟨s0, hs0, hmax⟩ := Finset.exists_max_image S Phi ⟨t, tS⟩
  set Smax := S.filter fun s => Phi s = Phi s0 with hSm
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image Smax (fun s => (breaks s).card)
    ⟨s0, Finset.mem_filter.2 ⟨hs0, rfl⟩⟩
  rw [hSm, Finset.mem_filter] at hs
  obtain ⟨sS, sPhi⟩ := hs
  refine le_trans (hmax t tS) (le_of_eq ?_)
  rw [← sPhi]
  have nb : ∀ j, j ∉ breaks s := by
    intro c hc
    set u : ZMod L → ℝ := fun j => s (c + j) with hu
    have uS : u ∈ S := (mem u).2 fun j => (mem s).1 sS _
    have uPhi : Phi u = Phi s := by
      simp only [hPhi]
      rw [hu, Dpi_shift]
      congr 2
      simp only [← add_assoc]
      exact Equiv.sum_comp (Equiv.addLeft c) (fun j => g (s j) (s (j + 1)))
    have ucard : (breaks u).card = (breaks s).card := by
      refine Finset.card_equiv (Equiv.addLeft c) fun j => ?_
      rw [mem_breaks, mem_breaks, Equiv.coe_addLeft, hu]
      simp only [add_assoc, add_sub_assoc]
    have u0 : (0 : ZMod L) ∈ breaks u := by
      rw [mem_breaks] at hc ⊢
      simpa only [hu, zero_add, zero_sub, ← sub_eq_add_neg] using hc
    have lS : reflL u ∈ S := by
      refine (mem _).2 fun j => ?_
      unfold reflL
      split_ifs <;> exact (mem u).1 uS _
    have rS : reflR u ∈ S := by
      refine (mem _).2 fun j => ?_
      unfold reflR
      split_ifs <;> exact (mem u).1 uS _
    have un := nn u uS
    have pu := Dpi_pos w hw u un
    have pl := Dpi_pos w hw _ (nn _ lS)
    have pr := Dpi_pos w hw _ (nn _ rS)
    have cs : Dpi w u ^ 2 ≤ Dpi w (reflL u) * Dpi w (reflR u) := by
      have := cut_cs w (u 0) (u ((L / 2 : ℕ) : ZMod L)) (un _) (un _) (Xl u) (Yl u)
      rw [← Dpi_split h4, ← (Dpi_refl h4 w u).1, ← (Dpi_refl h4 w u).2] at this
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) this
    have lg := Real.log_le_log (pow_pos pu 2) cs
    rw [Real.log_pow, Real.log_mul pl.ne' pr.ne'] at lg
    have sm := sum_refl h4 u g gsym
    have two : 2 * Phi u ≤ Phi (reflL u) + Phi (reflR u) := by
      have e : (∑ j, g (reflL u j) (reflL u (j + 1))) / (L : ℝ)
          + (∑ j, g (reflR u j) (reflR u (j + 1))) / L
          = 2 * ((∑ j, g (u j) (u (j + 1))) / L) := by
        rw [← add_div, sm, mul_div_assoc]
      push_cast at lg
      simp only [hPhi]
      linarith
    have m1 := hmax _ lS
    have m2 := hmax _ rS
    have l1 : reflL u ∈ Smax := Finset.mem_filter.2 ⟨lS, by linarith⟩
    have r1 : reflR u ∈ Smax := Finset.mem_filter.2 ⟨rS, by linarith⟩
    have k1 := hmin _ l1
    have k2 := hmin _ r1
    have := breaks_refl h4 u u0
    omega
  have hp := no_breaks s nb
  have e1 : ∀ j, g (s j) (s (j + 1)) = g (s 0) (s 1) := by
    intro j
    have hb := nb j
    have : Fact (1 < L) := ⟨by omega⟩
    have h2 : 2 ∣ L := dvd_trans (by norm_num) h4
    have ev : (j + 1).val % 2 = (j.val + 1) % 2 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ h2]
    have a : s j = if j.val % 2 = 0 then s 0 else s 1 := congrFun hp j
    have b : s (j + 1) = if (j + 1).val % 2 = 0 then s 0 else s 1 := congrFun hp (j + 1)
    rw [a, b, ev]
    rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h0
    · have : (j.val + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (j.val + 1) % 2 = 0 := by omega
      simp [h0, this, gsym (s 1)]
  have e2 : Real.log (Dpi w s) = g (s 0) (s 1) := by
    simp only [hg]
    rw [← hp]
  simp only [hPhi]
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, e2, mul_div_cancel_left₀ _ hL0.ne', sub_self]

lemma chess_b (h4 : 4 ∣ L) (w : ℝ) (hw : 0 < w) (u : ZMod L → ℝ) (un : ∀ j, 0 ≤ u j)
    (uw : ∀ j, u j ≤ w) :
    Real.log (Dpi w u)
      ≤ (∑ j, Real.log (Dpi w (pairRing L (u j) (u (j + 1))))) / L
        - u 0 ^ 2 * (cf w ((Xl u).map fun b => b ^ 2) - cf w ((Yl u).map fun b => b ^ 2)) ^ 2
            / 72 := by
  have lnn : ∀ j, 0 ≤ reflL u j := fun j => by unfold reflL; split_ifs <;> exact un _
  have rnn : ∀ j, 0 ≤ reflR u j := fun j => by unfold reflR; split_ifs <;> exact un _
  have pu := Dpi_pos w hw u un
  have pl := Dpi_pos w hw _ lnn
  have pr := Dpi_pos w hw _ rnn
  have al := chess_a h4 w hw _ lnn
  have ar := chess_a h4 w hw _ rnn
  have sm := sum_refl h4 u (fun x y => Real.log (Dpi w (pairRing L x y)))
    (fun x y => by rw [pair_swap w x y h4])
  have e : (∑ j, Real.log (Dpi w (pairRing L (reflL u j) (reflL u (j + 1))))) / (L : ℝ)
      + (∑ j, Real.log (Dpi w (pairRing L (reflR u j) (reflR u (j + 1))))) / L
      = 2 * ((∑ j, Real.log (Dpi w (pairRing L (u j) (u (j + 1))))) / L) := by
    rw [← add_div, sm, mul_div_assoc]
  have cs := cut_cs w (u 0) (u ((L / 2 : ℕ) : ZMod L)) (un _) (un _) (Xl u) (Yl u)
  rw [← Dpi_split h4, ← (Dpi_refl h4 w u).1, ← (Dpi_refl h4 w u).2] at cs
  have xb : ∀ x ∈ Xl u, 0 ≤ x ∧ x ≤ w := by
    intro x hx
    simp only [Xl, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨un _, uw _⟩
  have yb : ∀ x ∈ Yl u, 0 ≤ x ∧ x ≤ w := by
    intro x hx
    simp only [Yl, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨un _, uw _⟩
  have nl := norm_bound w (u 0) (u ((L / 2 : ℕ) : ZMod L)) hw (un _) (uw _) (un _) (uw _)
    (Xl u) xb
  have nr := norm_bound w (u 0) (u ((L / 2 : ℕ) : ZMod L)) hw (un _) (uw _) (un _) (uw _)
    (Yl u) yb
  rw [← (Dpi_refl h4 w u).1] at nl
  rw [← (Dpi_refl h4 w u).2] at nr
  have hX : 0 < H w (Xl u) 0 0 := lt_of_lt_of_le (pow_pos hw _) (H_good w hw _).low
  have kY : 0 < H w (Yl u) 0 0 := lt_of_lt_of_le (pow_pos hw _) (H_good w hw _).low
  rw [cf_eq w hw, cf_eq w hw]
  set P := Dpi w (reflL u) with hP
  set Q := Dpi w (reflR u) with hQ
  set d := H w (Xl u) 0 0 * (u 0 * H w (Yl u) 1 0) - u 0 * H w (Xl u) 1 0 * H w (Yl u) 0 0
    with hd
  set G := u 0 ^ 2 * (H w (Xl u) 1 0 / H w (Xl u) 0 0 - H w (Yl u) 1 0 / H w (Yl u) 0 0) ^ 2
    with hG
  have dG : d ^ 2 = G * (H w (Xl u) 0 0 ^ 2 * H w (Yl u) 0 0 ^ 2) := by
    rw [hd, hG]
    field_simp
    ring
  have G0 : 0 ≤ G := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have PQ : 0 < P * Q := mul_pos pl pr
  have q : G / 36 ≤ d ^ 2 / (P * Q) := by
    rw [le_div_iff₀ PQ, dG]
    have h1 : P * Q ≤ (6 * H w (Xl u) 0 0 ^ 2) * (6 * H w (Yl u) 0 0 ^ 2) :=
      mul_le_mul nl nr pr.le (mul_nonneg (by norm_num) (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg G0 (by norm_num : (0 : ℝ) ≤ 36))
    refine le_trans h2 (le_of_eq ?_)
    ring
  have lg : 2 * Real.log (Dpi w u) ≤ Real.log P + Real.log Q - d ^ 2 / (P * Q) := by
    have pos : 0 < P * Q - d ^ 2 := lt_of_lt_of_le (pow_pos pu 2) (by linarith)
    have h1 : Real.log (Dpi w u ^ 2) ≤ Real.log (P * Q - d ^ 2) :=
      Real.log_le_log (pow_pos pu 2) (by linarith)
    have h2 : P * Q - d ^ 2 = P * Q * (1 - d ^ 2 / (P * Q)) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ PQ.ne']
    have h3 : 0 < 1 - d ^ 2 / (P * Q) := by
      rw [sub_pos, div_lt_one PQ]
      linarith
    rw [Real.log_pow, h2, Real.log_mul PQ.ne' h3.ne', Real.log_mul pl.ne' pr.ne'] at h1
    have h4' := Real.log_le_sub_one_of_pos h3
    push_cast at h1
    linarith
  linarith

end ring

end P5

theorem part5 : Chessboard := by
  intro L _ h4 w hw t ht
  refine ⟨P5.chess_a h4 w hw t ht, fun Z hZ hZw c => ?_⟩
  have tw : ∀ j, t j ≤ w := fun j =>
    (pow_le_pow_iff_left₀ (ht j) hw.le two_ne_zero).1 (le_trans (hZ j) hZw)
  have key := P5.chess_b h4 w hw (fun j => t (c + j)) (fun j => ht _) (fun j => tw _)
  have e1 : (P5.Xl fun j => t (c + j)).map (fun b => b ^ 2) = pathR t c := by
    simp only [P5.Xl, pathR, List.map_map]
    rfl
  have e2 : (P5.Yl fun j => t (c + j)).map (fun b => b ^ 2) = pathL t c := by
    simp only [P5.Yl, pathL, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ← sub_eq_add_neg]
  have e3 : (∑ j, Real.log (Dpi w (pairRing L (t (c + j)) (t (c + (j + 1))))))
      = ∑ j, Real.log (Dpi w (pairRing L (t j) (t (j + 1)))) := by
    simp only [← add_assoc]
    exact Equiv.sum_comp (Equiv.addLeft c)
      (fun j => Real.log (Dpi w (pairRing L (t j) (t (j + 1)))))
  rw [P5.Dpi_shift, e1, e2, e3, add_zero] at key
  exact key

end Ann

end

section

/-! Part 6, helper lemmas: the bulk function, the pair ring quantities. -/

open MeasureTheory Filter Matrix

namespace Ann.P6

/-- The square-root average. -/
noncomputable def J (x y : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) / (2 * Real.pi)

theorem bulk_eq (f : ℝ → ℝ) (x y : ℝ) : bulk f x y = -J x y + (f x + f y) / 2 := by
  unfold bulk J; ring

theorem bulk_symm (f : ℝ → ℝ) (x y : ℝ) : bulk f x y = bulk f y x := by
  have h : J x y = J y x := by
    unfold J
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1; ring
  rw [bulk_eq, bulk_eq, h, add_comm (f x)]

theorem J_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : J x y ≤ x + y := by
  unfold J
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_le_iff₀ h2]
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun θ => √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) (g := fun _ => x + y) h2.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
    (fun θ _ => by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_nonneg hx hy)])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  linarith

theorem coercive {f : ℝ → ℝ} (hf : Admissible f) :
    ∃ B : ℝ, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y - B ≤ bulk f x y := by
  obtain ⟨hc, C, hC, hev⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hg : ContinuousOn (fun x => 4 * x - f x) (Set.Icc 0 (max N 0)) :=
    (continuousOn_const.mul continuousOn_id).sub (hc.mono fun x hx => hx.1)
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have key : ∀ x : ℝ, 0 ≤ x → 4 * x - max B0 0 ≤ f x := by
    intro x hx
    by_cases h : x ≤ max N 0
    · have : 4 * x - f x ≤ B0 := hB0 ⟨x, ⟨hx, h⟩, rfl⟩
      linarith [le_max_left B0 0]
    · have h1 : N ≤ x := le_trans (le_max_left _ _) (le_of_lt (not_le.1 h))
      have h2 := hN x h1
      have h3 : 4 * x ≤ C * x := mul_le_mul_of_nonneg_right hC.le hx
      linarith [le_max_right B0 0]
  refine ⟨max B0 0, fun x y hx hy => ?_⟩
  rw [bulk_eq]
  linarith [key x hx, key y hy, J_le hx hy]

theorem continuousOn_bulk {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => bulk f p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have hJ : Continuous fun p : ℝ × ℝ => J p.1 p.2 := by
    unfold J
    refine Continuous.div_const ?_ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ : ℝ) => √(p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 * p.2 * Real.cos θ))
      (by
        show Continuous fun q : (ℝ × ℝ) × ℝ =>
          √(q.1.1 ^ 2 + q.1.2 ^ 2 + 2 * q.1.1 * q.1.2 * Real.cos q.2)
        fun_prop) _ _
  have h1 : ContinuousOn (fun p : ℝ × ℝ => f p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    hf.comp continuousOn_fst fun p hp => hp.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    hf.comp continuousOn_snd fun p hp => hp.2
  have h := (hJ.neg.continuousOn (s := Set.Ici 0 ×ˢ Set.Ici 0)).add ((h1.add h2).div_const 2)
  exact h.congr fun p _ => bulk_eq f p.1 p.2

/-- The minimum of the bulk function over the whole positive cone, with its equality cases. -/
theorem bulk_min {f : ℝ → ℝ} {x0 y0 : ℝ} (H : Hyp f x0 y0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bulk f x0 y0 ≤ bulk f x y ∧
      (bulk f x y = bulk f x0 y0 → (x = x0 ∧ y = y0) ∨ (x = y0 ∧ y = x0)) := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      bulk f x0 y0 ≤ bulk f a b ∧ (bulk f a b = bulk f x0 y0 → a = x0 ∧ b = y0) := by
    intro a b hb hab
    have hq : ((a, b) : ℝ × ℝ) ∈ quadrant := ⟨hb, hab⟩
    refine ⟨isMinOn_iff.1 H.min _ hq, fun he => ?_⟩
    have hm : IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant (a, b) := by
      refine isMinOn_iff.2 fun q hq' => ?_
      have := isMinOn_iff.1 H.min q hq'
      dsimp only at this ⊢
      rw [he]; exact this
    have := H.uniq _ hq hm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  rcases le_total y x with h | h
  · exact ⟨(key x y hy h).1, fun he => Or.inl ((key x y hy h).2 he)⟩
  · rw [bulk_symm f x y]
    refine ⟨(key y x hx h).1, fun he => Or.inr ?_⟩
    have := (key y x hx h).2 he
    exact ⟨this.2, this.1⟩

/-- Near-minimisers of the bulk function are near one of the two minimisers. -/
theorem stability {f : ℝ → ℝ} {x0 y0 : ℝ} (H : Hyp f x0 y0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → bulk f x y - bulk f x0 y0 < η →
      (|x - x0| ≤ ε ∧ |y - y0| ≤ ε) ∨ (|x - y0| ≤ ε ∧ |y - x0| ≤ ε) := by
  obtain ⟨B, hB⟩ := coercive H.adm
  obtain ⟨R, hR⟩ : ∃ R, R = bulk f x0 y0 + 1 + B := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = (Set.Icc 0 R ×ˢ Set.Icc 0 R) ∩
      ({p | ε ≤ max |p.1 - x0| |p.2 - y0|} ∩ {p | ε ≤ max |p.1 - y0| |p.2 - x0|}) := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  have hsub : K ⊆ Set.Ici 0 ×ˢ Set.Ici 0 := by
    rw [hK]
    intro p hp
    exact ⟨hp.1.1.1, hp.1.2.1⟩
  have far : ∀ x y : ℝ, ¬ ((|x - x0| ≤ ε ∧ |y - y0| ≤ ε) ∨ (|x - y0| ≤ ε ∧ |y - x0| ≤ ε)) →
      ε ≤ max |x - x0| |y - y0| ∧ ε ≤ max |x - y0| |y - x0| := by
    intro x y h
    obtain ⟨h1, h2⟩ := not_or.1 h
    constructor
    · by_contra c
      have := max_lt_iff.1 (not_le.1 c)
      exact h1 ⟨this.1.le, this.2.le⟩
    · by_contra c
      have := max_lt_iff.1 (not_le.1 c)
      exact h2 ⟨this.1.le, this.2.le⟩
  have inK : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → bulk f x y - bulk f x0 y0 < 1 →
      ¬ ((|x - x0| ≤ ε ∧ |y - y0| ≤ ε) ∨ (|x - y0| ≤ ε ∧ |y - x0| ≤ ε)) → (x, y) ∈ K := by
    intro x y hx hy h1 hfar
    have h2 := hB x y hx hy
    rw [hK]
    refine ⟨⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩, far x y hfar⟩
    · show x ≤ R
      linarith
    · show y ≤ R
      linarith
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x y hx hy h1 => ?_⟩
    by_contra c
    have := inK x y hx hy h1 c
    rw [he] at this
    exact this
  · obtain ⟨p, hp, hpmin⟩ := hKc.exists_isMinOn hne ((continuousOn_bulk H.adm.1).mono hsub)
    have hp0 := hsub hp
    have hgt : bulk f x0 y0 < bulk f p.1 p.2 := by
      have hm := bulk_min H hp0.1 hp0.2
      refine lt_of_le_of_ne hm.1 fun heq => ?_
      rw [hK] at hp
      obtain ⟨-, h1, h2⟩ := hp
      rcases hm.2 heq.symm with ⟨a, b⟩ | ⟨a, b⟩
      · have h1' : ε ≤ max |p.1 - x0| |p.2 - y0| := h1
        rw [a, b, sub_self, sub_self, abs_zero, max_self] at h1'
        linarith
      · have h2' : ε ≤ max |p.1 - y0| |p.2 - x0| := h2
        rw [a, b, sub_self, sub_self, abs_zero, max_self] at h2'
        linarith
    refine ⟨min (bulk f p.1 p.2 - bulk f x0 y0) 1, lt_min (by linarith) one_pos,
      fun x y hx hy h1 => ?_⟩
    by_contra c
    have hin := inK x y hx hy (lt_of_lt_of_le h1 (min_le_right _ _)) c
    have := isMinOn_iff.1 hpmin _ hin
    dsimp only at this
    linarith [lt_of_lt_of_le h1 (min_le_left _ _)]

theorem lamP_mul_lamM (w x y : ℝ) : lamP w x y * lamM w x y = (x * y) ^ 2 := by
  have h0 : 0 ≤ (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by
    have : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2
        = (w ^ 2 + (x - y) ^ 2) * (w ^ 2 + (x + y) ^ 2) := by ring
    rw [this]; positivity
  have hs := Real.sq_sqrt h0
  unfold lamM lamP
  linear_combination (-(1 : ℝ) / 4) * hs

theorem disc_eq (w x y : ℝ) : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2
    = (w ^ 2 + x ^ 2 - y ^ 2) ^ 2 + (2 * w * y) ^ 2 := by ring

theorem le_lamP (w x y : ℝ) : w ^ 2 + x ^ 2 ≤ lamP w x y := by
  have h : w ^ 2 + x ^ 2 - y ^ 2 ≤ √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [disc_eq]
    nlinarith [sq_nonneg (2 * w * y)]
  unfold lamP
  linarith

theorem lamP_pos {w : ℝ} (hw : 0 < w) (x y : ℝ) : 0 < lamP w x y :=
  lt_of_lt_of_le (by positivity) (le_lamP w x y)

theorem lower_lamP {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y + w * (x + y) / 2 ≤ lamP w x y := by
  have h : w * (x + y) ≤ √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2
        = (w ^ 2 + (x - y) ^ 2) * (w ^ 2 + (x + y) ^ 2) := by ring
    rw [e, mul_pow]
    exact mul_le_mul (by nlinarith [sq_nonneg (x - y)]) (by nlinarith [sq_nonneg w])
      (sq_nonneg _) (by positivity)
  unfold lamP
  nlinarith [sq_nonneg (x - y), sq_nonneg w]

/-- The ratio `(l- / l+) ^ m`. -/
noncomputable def q (m : ℕ) (w x y : ℝ) : ℝ := (lamM w x y / lamP w x y) ^ m

theorem q_eq {w : ℝ} (hw : 0 < w) (m : ℕ) (x y : ℝ) :
    q m w x y = (x * y / lamP w x y) ^ (2 * m) := by
  have hp := (lamP_pos hw x y).ne'
  unfold q
  rw [pow_mul]
  congr 1
  rw [div_pow, ← lamP_mul_lamM w x y]
  field_simp

theorem q_nonneg {w : ℝ} (hw : 0 < w) (m : ℕ) (x y : ℝ) : 0 ≤ q m w x y := by
  rw [q_eq hw, pow_mul]
  positivity

theorem q_le {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    q m w x y ≤ (max x y / (max x y + w)) ^ (2 * m) := by
  rw [q_eq hw]
  have hp := lamP_pos hw x y
  have hM : 0 ≤ max x y := le_trans hx (le_max_left _ _)
  refine pow_le_pow_left₀ (div_nonneg (mul_nonneg hx hy) hp.le) ?_ _
  rw [div_le_div_iff₀ hp (by linarith)]
  have h1 := lower_lamP hw hx hy
  have h2 : x * y * w ≤ max x y * (w * (x + y) / 2) := by
    have a : x * y ≤ max x y * ((x + y) / 2) := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h hy]
      · rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left h hx]
    have := mul_le_mul_of_nonneg_right a hw.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hM
  linarith

theorem tail_integral {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun w => (M / (M + w)) ^ (2 * m)) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi 0, (M / (M + w)) ^ (2 * m) = M / (2 * m - 1) := by
  rcases hM.eq_or_lt with h | h
  · subst h
    have e : Set.EqOn (fun w : ℝ => ((0 : ℝ) / (0 + w)) ^ (2 * m)) (fun _ => 0) (Set.Ioi 0) := by
      intro w _
      dsimp only
      rw [zero_div, zero_pow (by omega)]
    refine ⟨integrableOn_zero.congr_fun e.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi e]
    simp
  · obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 2 := ⟨2 * m - 2, by omega⟩
    have hc : (2 : ℝ) * m - 1 = n + 1 := by
      have : (2 : ℝ) * m = n + 2 := by exact_mod_cast hn
      linarith
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun w => -(M / (n + 1)) * (M / (M + w)) ^ (n + 1) :=
      ⟨_, rfl⟩
    have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt g ((M / (M + w)) ^ (2 * m)) w := by
      intro w hw
      have hw0 : (0 : ℝ) ≤ w := hw
      have hMw : M + w ≠ 0 := by positivity
      have h1 : HasDerivAt (fun w => M / (M + w)) (-M / (M + w) ^ 2) w := by
        have := (hasDerivAt_const w M).fun_div ((hasDerivAt_id w).const_add M) hMw
        simpa using this
      have h2 := (h1.fun_pow (n + 1)).const_mul (-(M / (n + 1)))
      rw [hg]
      refine h2.congr_deriv ?_
      rw [hn, Nat.add_sub_cancel, pow_add (M / (M + w)) n 2]
      push_cast
      field_simp
    have hpos : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ (M / (M + w)) ^ (2 * m) := by
      intro w _
      rw [pow_mul]; positivity
    have hlim : Tendsto g atTop (nhds 0) := by
      have h1 : Tendsto (fun w => M / (M + w)) atTop (nhds 0) :=
        Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_left _ M tendsto_id)
      have h2 := (h1.pow (n + 1)).const_mul (-(M / (n + 1)))
      rw [zero_pow (by omega), mul_zero] at h2
      rw [hg]; exact h2
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim, hg, hc]
    dsimp only
    rw [add_zero, div_self h.ne', one_pow]
    ring

theorem log_one_add_q {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    0 ≤ Real.log (1 + q m w x y) ∧
      Real.log (1 + q m w x y) ≤ (max x y / (max x y + w)) ^ (2 * m) := by
  have h0 := q_nonneg hw m x y
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + q m w x y by linarith)
  linarith [q_le hw hx hy m]

theorem int_log_one_add_q {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun w => Real.log (1 + q m w x y)) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi 0, Real.log (1 + q m w x y) ≤ max x y / (2 * m - 1) := by
  have hM : 0 ≤ max x y := le_trans hx (le_max_left _ _)
  obtain ⟨hi, hv⟩ := tail_integral hM hm
  have hmeas : Measurable fun w => Real.log (1 + q m w x y) := by
    unfold q lamM lamP
    fun_prop
  have hint : IntegrableOn (fun w => Real.log (1 + q m w x y)) (Set.Ioi 0) := by
    refine Integrable.mono' hi hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw => ?_
    have h := log_one_add_q hw hx hy m
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine ⟨hint, ?_⟩
  rw [← hv]
  exact setIntegral_mono_on hint hi measurableSet_Ioi fun w hw => (log_one_add_q hw hx hy m).2

end Ann.P6

end

section

/-! Part 6: localisation of the minimisers. -/

open MeasureTheory Filter Matrix

namespace Ann.P6

theorem parity_succ {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h2 : 2 ∣ L) (k : ZMod L) :
    (k + 1).val % 2 = 0 ↔ ¬ k.val % 2 = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ h2]
  omega

theorem sum_pairRing {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h2 : 2 ∣ L) (g : ℝ → ℝ) (x y : ℝ) :
    ∑ k, g (pairRing L x y k) = (L : ℝ) / 2 * (g x + g y) := by
  have hshift : ∑ k, g (pairRing L x y (k + 1)) = ∑ k, g (pairRing L x y k) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun k => g (pairRing L x y k)
  have hpt : ∀ k : ZMod L, g (pairRing L x y k) + g (pairRing L x y (k + 1)) = g x + g y := by
    intro k
    have h := parity_succ hL h2 k
    by_cases hk : k.val % 2 = 0
    · have h1 : ¬ (k + 1).val % 2 = 0 := fun c => h.1 c hk
      unfold pairRing
      rw [if_pos hk, if_neg h1]
    · have h1 : (k + 1).val % 2 = 0 := h.2 hk
      unfold pairRing
      rw [if_neg hk, if_pos h1, add_comm]
  have htot := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at htot
  linarith

/-- The uniform bound on the excess bulk energy of each adjacent pair of a minimiser. -/
theorem excess (h1 : DetFormula) (h2 : SpectralFormula) (h3 : BulkFormula) (h4 : PairFormula)
    (h5 : Chessboard) {f : ℝ → ℝ} {x0 y0 : ℝ} (H : Hyp f x0 y0) {η : ℝ} (hη : 0 < η) :
    ∃ Lc : ℕ, 4 ≤ Lc ∧ ∀ (L : ℕ) [NeZero L], Lc ≤ L → 4 ∣ L → ∀ t : ZMod L → ℝ, IsRingMin f t →
      ∀ j, bulk f (t j) (t (j + 1)) - bulk f x0 y0 < η := by
  have hy0 : 0 ≤ y0 := H.mem.1
  have hlt := H.lt
  have hx0 : 0 < x0 := lt_of_le_of_lt hy0 hlt
  obtain ⟨es, hes⟩ : ∃ es, es = bulk f x0 y0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := coercive H.adm
  have hBe : 0 ≤ B + es := by
    have := hB x0 y0 hx0.le hy0
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = y0 / x0 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ div_nonneg hy0 hx0.le
  have hr1 : r < 1 := by rw [hr, div_lt_one hx0]; exact hlt
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun w => x0 ^ 2 / (x0 ^ 2 + w ^ 2) := ⟨_, rfl⟩
  have hbint : IntegrableOn b (Set.Ioi 0) := by
    have h := (integrable_inv_one_add_sq.comp_div hx0.ne').integrableOn (s := Set.Ioi (0 : ℝ))
    refine h.congr_fun (fun w _ => ?_) measurableSet_Ioi
    rw [hb]
    dsimp only
    field_simp
  obtain ⟨K, hK⟩ : ∃ K, K = ∫ w in Set.Ioi 0, b w := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ setIntegral_nonneg measurableSet_Ioi fun w _ => by rw [hb]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun m : ℕ => 8 * (B + es) / (Real.pi * (2 * m - 1))
      + 2 * (4 / Real.pi * (r ^ (2 * m) / (1 - r ^ 2) * K)) := ⟨_, rfl⟩
  have hδlim : Tendsto δ atTop (nhds 0) := by
    have a : Tendsto (fun m : ℕ => Real.pi * (2 * (m : ℝ) - 1)) atTop atTop := by
      refine Tendsto.const_mul_atTop Real.pi_pos ?_
      exact tendsto_atTop_add_const_right _ (-1)
        (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
    have c : Tendsto (fun m : ℕ => r ^ (2 * m)) atTop (nhds 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r ^ 2 by positivity)
        (show r ^ 2 < 1 by linarith)
      simpa only [← pow_mul] using this
    have d := (tendsto_const_nhds (x := 8 * (B + es))).div_atTop a
    have e := (((c.div_const (1 - r ^ 2)).mul_const K).const_mul (4 / Real.pi)).const_mul 2
    have := d.add e
    rw [zero_div, zero_mul, mul_zero, mul_zero, add_zero] at this
    rw [hδ]; exact this
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (hδlim.eventually_lt_const hη)
  refine ⟨4 * (M0 + 2), by omega, ?_⟩
  intro L _ hL h4L t ht j
  obtain ⟨m, hm⟩ := h4L
  have h4L : 4 ∣ L := ⟨m, hm⟩
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hmM : M0 ≤ m := by omega
  have hL4 : 4 ≤ L := by omega
  have h2L : 2 ∣ L := dvd_trans (by norm_num) h4L
  have hLm : (L : ℝ) = 4 * m := by exact_mod_cast hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hLR : (8 : ℝ) ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have h2m : (3 : ℝ) ≤ 2 * m - 1 := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htnn := ht.1
  -- the spectral formula for rings
  have hsp : ∀ u : ZMod L → ℝ, (∀ w : ℝ, 0 < w → 0 < D0 w u) ∧
      IntegrableOn (fun w => Real.log (D0 w u / w ^ L)) (Set.Ioi 0) ∧
      absSum u = 2 / Real.pi * ∫ w in Set.Ioi 0, Real.log (D0 w u / w ^ L) := by
    intro u
    have h := h2 (ZMod L) (ringMatrix u) (ringMatrix_isHermitian u) (fun w => D0 w u)
      (h1 L hL4 h4L u)
    rw [ZMod.card] at h
    exact h
  have hE : ∀ u : ZMod L → ℝ, energy f u
      = -(2 / Real.pi * ∫ w in Set.Ioi 0, Real.log (D0 w u / w ^ L)) + ∑ j, f (u j) := by
    intro u; unfold energy; rw [(hsp u).2.2]
  have hwL : ∀ w : ℝ, w ^ L = (w ^ 2) ^ (2 * m) := by
    intro w
    rw [← pow_mul]; congr 1; omega
  -- the two logarithms for a pair ring
  have hfac : ∀ w : ℝ, 0 < w → ∀ x y : ℝ,
      lamP w x y ^ m - lamM w x y ^ m = lamP w x y ^ m * (1 - q m w x y) ∧
      lamP w x y ^ m + lamM w x y ^ m = lamP w x y ^ m * (1 + q m w x y) := by
    intro w hw x y
    have hp : lamP w x y ^ m ≠ 0 := pow_ne_zero _ (lamP_pos hw x y).ne'
    have e : lamP w x y ^ m * q m w x y = lamM w x y ^ m := by
      unfold q; rw [div_pow]; exact mul_div_cancel₀ _ hp
    exact ⟨by rw [mul_sub, mul_one, e], by rw [mul_add, mul_one, e]⟩
  have hlogsq : ∀ w : ℝ, 0 < w → ∀ x y c : ℝ, c ≠ 0 →
      Real.log ((lamP w x y ^ m * c) ^ 2 / w ^ L)
        = (2 * m : ℕ) * Real.log (lamP w x y / w ^ 2) + 2 * Real.log c := by
    intro w hw x y c hc
    have hp := (lamP_pos hw x y).ne'
    have hw2 : (w ^ 2) ^ (2 * m) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hw.ne')
    have e : (lamP w x y ^ m * c) ^ 2 / w ^ L = (lamP w x y / w ^ 2) ^ (2 * m) * c ^ 2 := by
      rw [hwL, div_pow, mul_pow, ← pow_mul, mul_comm m 2]
      field_simp
    rw [e, Real.log_mul (pow_ne_zero _ (div_ne_zero hp (pow_ne_zero _ hw.ne')))
      (pow_ne_zero _ hc), Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  -- integral of the main term
  have hmain : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      IntegrableOn (fun w => ((2 * m : ℕ) : ℝ) * Real.log (lamP w x y / w ^ 2)) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi 0, ((2 * m : ℕ) : ℝ) * Real.log (lamP w x y / w ^ 2)
        = (2 * m : ℕ) * (Real.pi * J x y) := by
    intro x y hx hy
    obtain ⟨hi, hv⟩ := h3 x y hx hy
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    congr 1
    unfold J
    rw [← hv]
    field_simp
  -- upper bound: compare with the period-two ring
  have hup : energy f t ≤ L * es + 4 / Real.pi * (r ^ (2 * m) / (1 - r ^ 2) * K) := by
    have hPnn : ∀ k, 0 ≤ pairRing L x0 y0 k := by
      intro k; unfold pairRing; split_ifs
      · exact hx0.le
      · exact hy0
    have hle := ht.2 _ hPnn
    have hpt : ∀ w ∈ Set.Ioi (0 : ℝ),
        ((2 * m : ℕ) : ℝ) * Real.log (lamP w x0 y0 / w ^ 2)
            - 2 * (r ^ (2 * m) / (1 - r ^ 2) * b w)
          ≤ Real.log (D0 w (pairRing L x0 y0) / w ^ L) := by
      intro w hw
      have hw0 : (0 : ℝ) < w := hw
      have hp := lamP_pos hw0 x0 y0
      have hD := (h4 L m hm w x0 y0).1
      rw [(hfac w hw0 x0 y0).1] at hD
      have hDpos := (hsp (pairRing L x0 y0)).1 w hw0
      rw [hD] at hDpos ⊢
      have hb0 : 0 ≤ b w := by rw [hb]; positivity
      have hb1 : b w ≤ 1 := by
        rw [hb]
        dsimp only
        rw [div_le_one (by positivity)]
        nlinarith
      have hq0 := q_nonneg hw0 m x0 y0
      have hqb : q m w x0 y0 ≤ r ^ (2 * m) * b w := by
        have a : x0 * y0 / lamP w x0 y0 ≤ r * b w := by
          have e : r * b w = x0 * y0 / (w ^ 2 + x0 ^ 2) := by
            rw [hr, hb]
            dsimp only
            rw [add_comm (w ^ 2)]
            field_simp
          rw [e]
          exact div_le_div_of_nonneg_left (mul_nonneg hx0.le hy0) (by positivity)
            (le_lamP w x0 y0)
        rw [q_eq hw0]
        refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg hx0.le hy0) hp.le) a _).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
        exact pow_le_of_le_one hb0 hb1 (by omega)
      have hqr : q m w x0 y0 ≤ r ^ 2 := by
        refine hqb.trans ?_
        refine (mul_le_of_le_one_right (pow_nonneg hr0 _) hb1).trans ?_
        exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
      have h1q : 0 < 1 - q m w x0 y0 := by linarith
      rw [hlogsq w hw0 x0 y0 _ h1q.ne']
      have hlog : -(r ^ (2 * m) / (1 - r ^ 2) * b w) ≤ Real.log (1 - q m w x0 y0) := by
        have a := Real.one_sub_inv_le_log_of_pos h1q
        have c : (1 - q m w x0 y0)⁻¹ - 1 ≤ r ^ (2 * m) / (1 - r ^ 2) * b w := by
          have e : (1 - q m w x0 y0)⁻¹ - 1 = q m w x0 y0 / (1 - q m w x0 y0) := by
            field_simp
            ring
          rw [e, div_mul_eq_mul_div]
          exact div_le_div₀ (mul_nonneg (pow_nonneg hr0 _) hb0) hqb hr2 (by linarith)
        linarith
      linarith
    have hi1 := (hmain x0 y0 hx0.le hy0).1
    have hi2 : IntegrableOn (fun w => 2 * (r ^ (2 * m) / (1 - r ^ 2) * b w)) (Set.Ioi 0) :=
      (hbint.const_mul _).const_mul 2
    have hm' := setIntegral_mono_on (hi1.sub hi2) (hsp (pairRing L x0 y0)).2.1 measurableSet_Ioi hpt
    simp only [Pi.sub_apply] at hm'
    rw [integral_sub hi1 hi2, (hmain x0 y0 hx0.le hy0).2, integral_const_mul,
      integral_const_mul, ← hK] at hm'
    have hval := hE (pairRing L x0 y0)
    rw [sum_pairRing hL4 h2L] at hval
    have hm'' := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 / Real.pi by positivity)
    have e : 2 / Real.pi * (((2 * m : ℕ) : ℝ) * (Real.pi * J x0 y0)
          - 2 * (r ^ (2 * m) / (1 - r ^ 2) * K))
        = L * J x0 y0 - 4 / Real.pi * (r ^ (2 * m) / (1 - r ^ 2) * K) := by
      rw [hLm]; push_cast; field_simp; ring
    have e' : (L : ℝ) * es = -(L * J x0 y0) + (L : ℝ) / 2 * (f x0 + f y0) := by
      rw [hes, bulk_eq]; ring
    linarith
  -- lower bound: chessboard
  have hlow : ∑ k, bulk f (t k) (t (k + 1))
      - (∑ k, 4 / (Real.pi * L) * (max (t k) (t (k + 1)) / (2 * m - 1))) ≤ energy f t := by
    have hpt : ∀ w ∈ Set.Ioi (0 : ℝ), Real.log (D0 w t / w ^ L) ≤
        (∑ k, (((2 * m : ℕ) : ℝ) * Real.log (lamP w (t k) (t (k + 1)) / w ^ 2)
          + 2 * Real.log (1 + q m w (t k) (t (k + 1))))) / L := by
      intro w hw
      have hw0 : (0 : ℝ) < w := hw
      have hD0 := (hsp t).1 w hw0
      have hprod : 0 ≤ ∏ k, t k := Finset.prod_nonneg fun k _ => htnn k
      have hle : D0 w t ≤ Dpi w t := by unfold D0 Dpi; linarith
      have hDpi : 0 < Dpi w t := lt_of_lt_of_le hD0 hle
      have hw0L : 0 < w ^ L := pow_pos hw0 _
      have hchess := (h5 L h4L w hw0 t htnn).1
      have hterm : ∀ k, Real.log (Dpi w (pairRing L (t k) (t (k + 1))))
          = (((2 * m : ℕ) : ℝ) * Real.log (lamP w (t k) (t (k + 1)) / w ^ 2)
              + 2 * Real.log (1 + q m w (t k) (t (k + 1)))) + Real.log (w ^ L) := by
        intro k
        have hq0 := q_nonneg hw0 m (t k) (t (k + 1))
        have h1q : (1 + q m w (t k) (t (k + 1))) ≠ 0 := by positivity
        have hD := (h4 L m hm w (t k) (t (k + 1))).2
        rw [(hfac w hw0 _ _).2] at hD
        have hne : (lamP w (t k) (t (k + 1)) ^ m * (1 + q m w (t k) (t (k + 1)))) ^ 2 ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (lamP_pos hw0 _ _).ne') h1q)
        rw [hD, ← hlogsq w hw0 _ _ _ h1q, Real.log_div hne hw0L.ne']
        ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hLpos.ne'] at hchess
      rw [Real.log_div hD0.ne' hw0L.ne']
      have := Real.log_le_log hD0 hle
      linarith
    have hik : ∀ k : ZMod L, IntegrableOn (fun w =>
        ((2 * m : ℕ) : ℝ) * Real.log (lamP w (t k) (t (k + 1)) / w ^ 2)
          + 2 * Real.log (1 + q m w (t k) (t (k + 1)))) (Set.Ioi 0) := fun k =>
      (hmain _ _ (htnn _) (htnn _)).1.add
        ((int_log_one_add_q (htnn _) (htnn _) hm1).1.const_mul 2)
    have hvk : ∀ k : ZMod L, ∫ w in Set.Ioi 0,
        (((2 * m : ℕ) : ℝ) * Real.log (lamP w (t k) (t (k + 1)) / w ^ 2)
          + 2 * Real.log (1 + q m w (t k) (t (k + 1))))
        ≤ (2 * m : ℕ) * (Real.pi * J (t k) (t (k + 1)))
          + 2 * (max (t k) (t (k + 1)) / (2 * m - 1)) := by
      intro k
      have a := int_log_one_add_q (htnn k) (htnn (k + 1)) hm1
      rw [integral_add (hmain _ _ (htnn _) (htnn _)).1 (a.1.const_mul 2),
        (hmain _ _ (htnn _) (htnn _)).2, integral_const_mul]
      linarith [a.2]
    have hsum := (integrable_finsetSum (μ := volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ
      fun k _ => hik k).div_const (L : ℝ)
    have hm' := setIntegral_mono_on (hsp t).2.1 hsum measurableSet_Ioi hpt
    rw [integral_div, integral_finsetSum _ fun k _ => hik k] at hm'
    have hm'' := hm'.trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ => hvk k) hLpos.le)
    have hm3 := mul_le_mul_of_nonneg_left hm'' (show 0 ≤ 2 / Real.pi by positivity)
    have e : 2 / Real.pi * ((∑ k : ZMod L, (((2 * m : ℕ) : ℝ) * (Real.pi * J (t k) (t (k + 1)))
          + 2 * (max (t k) (t (k + 1)) / (2 * m - 1)))) / L)
        = ∑ k, J (t k) (t (k + 1))
          + ∑ k, 4 / (Real.pi * L) * (max (t k) (t (k + 1)) / (2 * m - 1)) := by
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : (2 : ℝ) * m - 1 ≠ 0 := by linarith
      have hmne : (m : ℝ) ≠ 0 := by linarith
      rw [hLm]; push_cast; field_simp; ring
    have hf : ∑ k, bulk f (t k) (t (k + 1)) = -(∑ k, J (t k) (t (k + 1))) + ∑ k, f (t k) := by
      have hs : ∑ k, f (t (k + 1)) = ∑ k, f (t k) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun k => f (t k)
      rw [Finset.sum_congr rfl fun k _ => bulk_eq f (t k) (t (k + 1)), Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hs]
      ring
    have hval := hE t
    linarith
  -- conclusion
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k, t k := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun k _ => htnn k
  have hTs : ∑ k, t (k + 1) = T := by
    rw [hT]; exact Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) t
  have hD : (0 : ℝ) < Real.pi * (2 * m - 1) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 / (Real.pi * L * (2 * m - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (mul_pos (mul_pos Real.pi_pos hLpos) (by linarith))]
    have : 3 * 8 * 3 ≤ Real.pi * L * (2 * m - 1) :=
      mul_le_mul (mul_le_mul hpi.le hLR (by norm_num) Real.pi_pos.le) h2m (by norm_num)
        (mul_nonneg Real.pi_pos.le hLpos.le)
    linarith
  have hM : ∑ k, 4 / (Real.pi * L) * (max (t k) (t (k + 1)) / (2 * m - 1)) ≤ c * T := by
    have a : ∀ k ∈ Finset.univ, 4 / (Real.pi * L) * (max (t k) (t (k + 1)) / (2 * m - 1))
        ≤ 4 / (Real.pi * L) * ((t k + t (k + 1)) / (2 * m - 1)) := by
      intro k _
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith))
        (by positivity)
      exact max_le (by linarith [htnn (k + 1)]) (by linarith [htnn k])
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    have hne : (2 : ℝ) * m - 1 ≠ 0 := by linarith
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← hT, hTs, hc]
    field_simp
    ring
  obtain ⟨n, hn⟩ : ∃ n, n = 4 / Real.pi * (r ^ (2 * m) / (1 - r ^ 2) * K) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (pow_nonneg hr0 _) hr2.le) hK0)
  have hex : ∑ k, (bulk f (t k) (t (k + 1)) - es) ≤ c * T + n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← hn] at hup
    linarith
  have hco : 2 * T - L * (B + es) ≤ ∑ k, (bulk f (t k) (t (k + 1)) - es) := by
    have a : ∀ k ∈ Finset.univ, t k + t (k + 1) - (B + es) ≤ bulk f (t k) (t (k + 1)) - es := by
      intro k _
      linarith [hB _ _ (htnn k) (htnn (k + 1))]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum a)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hT, hTs, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hTle : T ≤ L * (B + es) + n := by
    have := mul_le_of_le_one_left hT0 hc1
    linarith
  have htot : ∑ k, (bulk f (t k) (t (k + 1)) - es) ≤ δ m := by
    refine hex.trans ?_
    have a := mul_le_mul_of_nonneg_left hTle hc0
    have d := mul_le_of_le_one_left hn0 hc1
    have e : c * (L * (B + es)) = 8 * (B + es) / (Real.pi * (2 * m - 1)) := by
      have hne : (2 : ℝ) * m - 1 ≠ 0 := by linarith
      rw [hc]
      field_simp
    rw [hδ]
    dsimp only
    rw [← hn, ← e]
    linarith
  have hsingle : bulk f (t j) (t (j + 1)) - es ≤ ∑ k, (bulk f (t k) (t (k + 1)) - es) := by
    refine Finset.single_le_sum (f := fun k => bulk f (t k) (t (k + 1)) - es) (fun k _ => ?_)
      (Finset.mem_univ j)
    have := (bulk_min H (htnn k) (htnn (k + 1))).1
    rw [hes]; linarith
  rw [← hes]
  exact lt_of_le_of_lt (hsingle.trans htot) (hM0 m hmM)

end Ann.P6

namespace Ann

theorem part6 : DetFormula → SpectralFormula → BulkFormula → PairFormula → Chessboard →
    Localisation := by
  intro h1 h2 h3 h4 h5 f x0 y0 H ε hε
  have hlt := H.lt
  obtain ⟨ε', hε', hle, h3ε⟩ : ∃ ε' > (0 : ℝ), ε' ≤ ε ∧ ε' ≤ (x0 - y0) / 3 :=
    ⟨min ε ((x0 - y0) / 3), lt_min hε (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη, hst⟩ := P6.stability H hε'
  obtain ⟨Lc, -, hLc⟩ := P6.excess h1 h2 h3 h4 h5 H hη
  refine ⟨Lc, fun L _ hL h4L t ht => ?_⟩
  have hpair : ∀ j, (|t j - x0| ≤ ε' ∧ |t (j + 1) - y0| ≤ ε') ∨
      (|t j - y0| ≤ ε' ∧ |t (j + 1) - x0| ≤ ε') := fun j =>
    hst _ _ (ht.1 _) (ht.1 _) (hLc L hL h4L t ht j)
  have excl : ∀ a : ℝ, |a - x0| ≤ ε' → ¬ |a - y0| ≤ ε' := by
    intro a ha hb
    have h1' := abs_le.1 ha
    have h2' := abs_le.1 hb
    linarith [h1'.1, h2'.2]
  refine ⟨fun j => |t j - x0| ≤ ε', fun j => ?_, fun j hj => le_trans hj hle, fun j hj => ?_⟩
  · rcases hpair j with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun c => absurd b (excl _ c), fun c => absurd a c⟩
    · exact ⟨fun _ c => excl _ c a, fun _ => b⟩
  · rcases hpair j with ⟨a, _⟩ | ⟨a, _⟩
    · exact absurd a hj
    · exact le_trans a hle

end Ann

end

section

/-! Part 7: the gain. Section 7 of the paper proof. -/

namespace Ann
namespace P7

open Finset

/-! ### Continued fractions of sequences -/

noncomputable def G (w : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℝ := cf w ((List.range N).map a)

lemma G_zero (w : ℝ) (a : ℕ → ℝ) : G w a 0 = 1 / w := by
  simp [G, cf]

lemma G_succ (w : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    G w a (N + 1) = 1 / (w + a 0 * G w (fun i => a (i + 1)) N) := by
  unfold G
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma G_bounds {w : ℝ} (hw : 0 < w) (N : ℕ) :
    ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) → 0 < G w a N ∧ G w a N ≤ 1 / w := by
  induction N with
  | zero =>
    intro a _
    rw [G_zero]
    exact ⟨by positivity, le_refl _⟩
  | succ N ih =>
    intro a ha
    have h := ih (fun i => a (i + 1)) (fun i => ha _)
    have h0 : 0 ≤ a 0 * G w (fun i => a (i + 1)) N := mul_nonneg (ha 0) h.1.le
    rw [G_succ]
    exact ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le hw (by linarith)⟩

lemma G_lower {w Z : ℝ} (hw : 0 < w) (hZ : Z ≤ w ^ 2) (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (haZ : ∀ i, a i ≤ Z) : 1 / (2 * w) ≤ G w a N := by
  cases N with
  | zero =>
    rw [G_zero]
    exact one_div_le_one_div_of_le hw (by linarith)
  | succ N =>
    have h := G_bounds hw N (fun i => a (i + 1)) (fun i => ha _)
    have h0 : 0 ≤ a 0 * G w (fun i => a (i + 1)) N := mul_nonneg (ha 0) h.1.le
    have h1 : a 0 * G w (fun i => a (i + 1)) N ≤ w ^ 2 * (1 / w) :=
      mul_le_mul ((haZ 0).trans hZ) h.2 h.1.le (by positivity)
    have h2 : w ^ 2 * (1 / w) = w := by field_simp
    rw [G_succ]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma G_diff (w : ℝ) (hw : 0 < w) (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    G w a (N + 1) - G w b (N + 1) =
      -(G w a (N + 1) * G w b (N + 1)) *
        ((a 0 - b 0) * G w (fun i => a (i + 1)) N
          + b 0 * (G w (fun i => a (i + 1)) N - G w (fun i => b (i + 1)) N)) := by
  have h1 := G_bounds hw N (fun i => a (i + 1)) (fun i => ha _)
  have h2 := G_bounds hw N (fun i => b (i + 1)) (fun i => hb _)
  have h3 : 0 < w + a 0 * G w (fun i => a (i + 1)) N := by
    have := mul_nonneg (ha 0) h1.1.le
    linarith
  have h4 : 0 < w + b 0 * G w (fun i => b (i + 1)) N := by
    have := mul_nonneg (hb 0) h2.1.le
    linarith
  rw [G_succ, G_succ]
  field_simp
  ring

noncomputable def U (w : ℝ) (a b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, |a k - b k| * (∏ i ∈ range k, b i) / w ^ (2 * k + 3)

lemma U_succ (w : ℝ) (hw : 0 < w) (a b : ℕ → ℝ) (N : ℕ) :
    U w a b (N + 1) = |a 0 - b 0| / w ^ 3
      + b 0 / w ^ 2 * U w (fun i => a (i + 1)) (fun i => b (i + 1)) N := by
  unfold U
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [prod_range_succ']
    have : w ^ (2 * (k + 1) + 3) = w ^ 2 * w ^ (2 * k + 3) := by
      rw [← pow_add]
      congr 1
      ring
    rw [this]
    field_simp

lemma G_diff_le (w : ℝ) (hw : 0 < w) (N : ℕ) :
    ∀ a b : ℕ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → |G w a N - G w b N| ≤ U w a b N := by
  induction N with
  | zero =>
    intro a b _ _
    simp [G_zero, U]
  | succ N ih =>
    intro a b ha hb
    have hga := G_bounds hw (N + 1) a ha
    have hgb := G_bounds hw (N + 1) b hb
    have h1 := G_bounds hw N (fun i => a (i + 1)) (fun i => ha _)
    have hI := ih (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i => ha _) (fun i => hb _)
    have hgg : G w a (N + 1) * G w b (N + 1) ≤ 1 / w * (1 / w) :=
      mul_le_mul hga.2 hgb.2 hgb.1.le (by positivity)
    have hbr : |(a 0 - b 0) * G w (fun i => a (i + 1)) N
          + b 0 * (G w (fun i => a (i + 1)) N - G w (fun i => b (i + 1)) N)|
        ≤ |a 0 - b 0| * (1 / w) + b 0 * U w (fun i => a (i + 1)) (fun i => b (i + 1)) N := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos h1.1]
        exact mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (hb 0)]
        exact mul_le_mul_of_nonneg_left hI (hb 0)
    rw [G_diff w hw N a b ha hb, abs_mul, abs_neg,
      abs_of_pos (mul_pos hga.1 hgb.1), U_succ w hw]
    refine (mul_le_mul hgg hbr (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp

lemma G_diff_ge {w Z : ℝ} (hw : 0 < w) (hZ : Z ≤ w ^ 2) (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (haZ : ∀ i, a i ≤ Z) (hbZ : ∀ i, b i ≤ Z) :
    |a 0 - b 0| / (8 * w ^ 3)
        - b 0 / w ^ 2 * U w (fun i => a (i + 1)) (fun i => b (i + 1)) N
      ≤ |G w a (N + 1) - G w b (N + 1)| := by
  have hga := G_bounds hw (N + 1) a ha
  have hgb := G_bounds hw (N + 1) b hb
  have h1 := G_bounds hw N (fun i => a (i + 1)) (fun i => ha _)
  have hla := G_lower hw hZ (N + 1) a ha haZ
  have hlb := G_lower hw hZ (N + 1) b hb hbZ
  have hl1 := G_lower hw hZ N (fun i => a (i + 1)) (fun i => ha _) (fun i => haZ _)
  have hD := G_diff_le w hw N (fun i => a (i + 1)) (fun i => b (i + 1))
    (fun i => ha _) (fun i => hb _)
  set g1 := G w (fun i => a (i + 1)) N with hg1
  set d := G w (fun i => a (i + 1)) N - G w (fun i => b (i + 1)) N with hd
  set V := U w (fun i => a (i + 1)) (fun i => b (i + 1)) N with hV
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hD
  set P := G w a (N + 1) * G w b (N + 1) with hP
  have hP0 : 0 < P := mul_pos hga.1 hgb.1
  have hPu : P ≤ 1 / w * (1 / w) := mul_le_mul hga.2 hgb.2 hgb.1.le (by positivity)
  have hPl : 1 / (2 * w) * (1 / (2 * w)) ≤ P :=
    mul_le_mul hla hlb (by positivity) hga.1.le
  have hbr : |a 0 - b 0| * g1 - b 0 * V ≤ |(a 0 - b 0) * g1 + b 0 * d| := by
    have h := abs_sub_abs_le_abs_add ((a 0 - b 0) * g1) (b 0 * d)
    rw [abs_mul, abs_mul, abs_of_pos h1.1, abs_of_nonneg (hb 0)] at h
    have := mul_le_mul_of_nonneg_left hD (hb 0)
    linarith
  have hE : |G w a (N + 1) - G w b (N + 1)| = P * |(a 0 - b 0) * g1 + b 0 * d| := by
    rw [G_diff w hw N a b ha hb, abs_mul, abs_neg, abs_of_pos (mul_pos hga.1 hgb.1)]
  rw [hE]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbr hP0.le)
  have e1 : |a 0 - b 0| / (8 * w ^ 3)
      = 1 / (2 * w) * (1 / (2 * w)) * (|a 0 - b 0| * (1 / (2 * w))) := by
    field_simp
    ring
  have e2 : b 0 / w ^ 2 * V = 1 / w * (1 / w) * (b 0 * V) := by
    field_simp
  have i1 : 1 / (2 * w) * (1 / (2 * w)) * (|a 0 - b 0| * (1 / (2 * w)))
      ≤ P * (|a 0 - b 0| * g1) :=
    mul_le_mul hPl (mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)) (by positivity) hP0.le
  have i2 : P * (b 0 * V) ≤ 1 / w * (1 / w) * (b 0 * V) :=
    mul_le_mul_of_nonneg_right hPu (mul_nonneg (hb 0) hV0)
  rw [e1, e2, mul_sub]
  linarith

/-! ### Alternating rings -/

variable {L : ℕ} [NeZero L]

lemma sum_dist (g : ZMod L → ℝ) (hg : ∀ j, 0 ≤ g j) (p : ZMod L) (r : ℕ) (hr : 2 * r ≤ L) :
    ∑ i ∈ range r, g (p + 1 + 2 * (i : ZMod L)) ≤ ∑ j, g j := by
  have hinj : Set.InjOn (fun i : ℕ => p + 1 + 2 * (i : ZMod L)) (range r : Set ℕ) := by
    intro i hi i' hi' h
    rw [coe_range, Set.mem_Iio] at hi hi'
    have h1 : ((2 * i : ℕ) : ZMod L) = ((2 * i' : ℕ) : ZMod L) := by
      push_cast
      exact add_left_cancel h
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    omega
  rw [← sum_image (f := g) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)

omit [NeZero L] in
lemma S_even (S : ZMod L → Prop) (hS : ∀ j, S (j + 1) ↔ ¬ S j) (p : ZMod L) (i : ℕ) :
    S (p + 2 * (i : ZMod L)) ↔ S p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : p + 2 * ((i + 1 : ℕ) : ZMod L) = p + 2 * (i : ZMod L) + 1 + 1 := by
      push_cast
      ring
    rw [e, hS, hS, not_not, ih]

omit [NeZero L] in
lemma S_odd (S : ZMod L → Prop) (hS : ∀ j, S (j + 1) ↔ ¬ S j) (p : ZMod L) (i : ℕ) :
    S (p + 2 * (i : ZMod L) + 1) ↔ ¬ S p := by
  rw [hS, S_even S hS]

def ee (t : ZMod L → ℝ) (j : ZMod L) : ℝ := t j * (t (j + 1) ^ 2 - t (j - 1) ^ 2)

def Sig (t : ZMod L → ℝ) : ℝ := ∑ j, |ee t j|

lemma Sig_nonneg (t : ZMod L → ℝ) : 0 ≤ Sig t := sum_nonneg fun _ _ => abs_nonneg _

omit [NeZero L] in
lemma strong_D {xl : ℝ} (hxl : 0 < xl) (t : ZMod L → ℝ) (q : ZMod L) (hq : xl ≤ t q) :
    |t (q + 1) ^ 2 - t (q - 1) ^ 2| ≤ |ee t q| / xl := by
  rw [le_div_iff₀ hxl, ee, abs_mul, abs_of_pos (hxl.trans_le hq), mul_comm (t q)]
  exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)

lemma weak_diff {xl xu y1 : ℝ} (hxl : 0 < xl) {S : ZMod L → Prop} {t : ZMod L → ℝ}
    (h : Localised xl xu y1 S t) (p : ZMod L) (hp : ¬ S p) (r : ℕ) (hr : 2 * r ≤ L) :
    |t (p + 2 * (r : ZMod L)) ^ 2 - t p ^ 2| ≤ Sig t / xl := by
  have htel : t (p + 2 * (r : ZMod L)) ^ 2 - t p ^ 2
      = ∑ i ∈ range r, (t (p + 2 * ((i + 1 : ℕ) : ZMod L)) ^ 2 - t (p + 2 * (i : ZMod L)) ^ 2) := by
    rw [sum_range_sub (fun i : ℕ => t (p + 2 * (i : ZMod L)) ^ 2)]
    simp
  have hterm : ∀ i ∈ range r,
      |t (p + 2 * ((i + 1 : ℕ) : ZMod L)) ^ 2 - t (p + 2 * (i : ZMod L)) ^ 2|
        ≤ |ee t (p + 1 + 2 * (i : ZMod L))| / xl := by
    intro i _
    have e1 : p + 2 * ((i + 1 : ℕ) : ZMod L) = p + 1 + 2 * (i : ZMod L) + 1 := by
      push_cast
      ring
    have e2 : p + 2 * (i : ZMod L) = p + 1 + 2 * (i : ZMod L) - 1 := by ring
    have hs : S (p + 1 + 2 * (i : ZMod L)) := by
      have e3 : p + 1 + 2 * (i : ZMod L) = p + 2 * (i : ZMod L) + 1 := by ring
      rw [e3]
      exact (S_odd S h.alt p i).2 hp
    rw [e1, e2]
    exact strong_D hxl t _ (h.strong _ hs).1
  rw [htel]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_div]
  exact div_le_div_of_nonneg_right
    (sum_dist (fun j => |ee t j|) (fun _ => abs_nonneg _) p r hr) hxl.le

/-- Estimate (*). -/
lemma star {xl xu y1 : ℝ} (hxl : 0 < xl) (hlu : xl ≤ xu) (hy : y1 ≤ xu) {S : ZMod L → Prop}
    {t : ZMod L → ℝ} (h : Localised xl xu y1 S t) (c : ZMod L) (k : ℕ) (hk : 2 ≤ k)
    (hkL : 2 * (k + 1) ≤ L) :
    |t (c + (k : ZMod L)) ^ 2 - t (c - (k : ZMod L)) ^ 2|
        * (∏ i ∈ range (k - 1), t (c - ((i + 1 : ℕ) : ZMod L)) ^ 2)
      ≤ (k : ℝ) * (1 + 1 / xl) * (1 + xu ^ 2) ^ k * Sig t := by
  have hxu : 0 < xu := hxl.trans_le hlu
  have ht : ∀ j, 0 ≤ t j ∧ t j ≤ xu := by
    intro j
    by_cases hj : S j
    · exact ⟨hxl.le.trans (h.strong j hj).1, (h.strong j hj).2⟩
    · exact ⟨(h.weak j hj).1, (h.weak j hj).2.trans hy⟩
  have hz : ∀ j, t j ^ 2 ≤ xu ^ 2 := fun j => pow_le_pow_left₀ (ht j).1 (ht j).2 2
  have hSig := Sig_nonneg t
  set Z := xu ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set P := ∏ i ∈ range (k - 1), t (c - ((i + 1 : ℕ) : ZMod L)) ^ 2 with hP
  have hP0 : 0 ≤ P := prod_nonneg fun _ _ => sq_nonneg _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h1Z : (1 : ℝ) ≤ 1 + Z := by linarith
  have hil : (0 : ℝ) ≤ 1 / xl := by positivity
  -- the two shapes of the final bound
  have hfin : ∀ α β : ℝ, 0 ≤ α → α ≤ (1 + Z) ^ k → 0 ≤ β → β ≤ (1 + Z) ^ k →
      α * Sig t + β * ((k : ℝ) * (Sig t * (1 / xl)))
        ≤ (k : ℝ) * (1 + 1 / xl) * (1 + Z) ^ k * Sig t := by
    intro α β _ hα _ hβ
    have hM : 0 ≤ (1 + Z) ^ k := by positivity
    have a1 : α * Sig t ≤ (1 + Z) ^ k * ((k : ℝ) * Sig t) :=
      mul_le_mul hα (le_mul_of_one_le_left hSig hk1) hSig hM
    have a2 : β * ((k : ℝ) * (Sig t * (1 / xl)))
        ≤ (1 + Z) ^ k * ((k : ℝ) * (Sig t * (1 / xl))) :=
      mul_le_mul_of_nonneg_right hβ (by positivity)
    linear_combination a1 + a2
  by_cases hs : S (c - (k : ZMod L) + 1)
  · have hp : ¬ S (c - (k : ZMod L)) := (h.alt _).1 hs
    have hw := weak_diff hxl h _ hp k (by omega)
    have e : c - (k : ZMod L) + 2 * (k : ZMod L) = c + k := by ring
    rw [e] at hw
    have hPle : P ≤ Z ^ (k - 1) := by
      rw [hP]
      refine le_trans (prod_le_prod (g := fun _ => Z) (fun _ _ => sq_nonneg _)
        (fun _ _ => hz _)) (le_of_eq ?_)
      rw [prod_const, card_range]
    have hPle' : P ≤ (1 + Z) ^ k :=
      hPle.trans ((pow_le_pow_left₀ hZ0 (by linarith) _).trans
        (pow_le_pow_right₀ h1Z (by omega)))
    have h1 : |t (c + (k : ZMod L)) ^ 2 - t (c - (k : ZMod L)) ^ 2| * P
        ≤ (Sig t / xl) * P := mul_le_mul_of_nonneg_right hw hP0
    have h2 : (Sig t / xl) * P ≤ P * ((k : ℝ) * (Sig t * (1 / xl))) := by
      rw [mul_comm, mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk1) hP0
    have h3 := hfin 0 P le_rfl (by positivity) hP0 hPle'
    linarith
  · obtain ⟨q, hq1, hqk, hq2, hp⟩ :
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ k - 1 ∧ q ≤ 2 ∧ ¬ S (c - (q : ZMod L)) := by
      by_cases h1 : S (c - 1)
      · have e : c - (2 : ZMod L) + 1 = c - 1 := by ring
        have h2 : ¬ S (c - 2) := (h.alt _).1 (e ▸ h1)
        have hk2 : k ≠ 2 := by
          intro hk2
          apply hs
          have e' : c - (k : ZMod L) + 1 = c - 1 := by
            rw [hk2]
            push_cast
            ring
          rw [e']
          exact h1
        exact ⟨2, by omega, by omega, le_rfl, by exact_mod_cast h2⟩
      · exact ⟨1, le_rfl, by omega, by omega, by simpa using h1⟩
    have hPle : P ≤ t (c - (q : ZMod L)) ^ 2 * Z ^ (k - 2) := by
      have hm : q - 1 ∈ range (k - 1) := mem_range.2 (by omega)
      have e : q - 1 + 1 = q := by omega
      rw [hP, ← mul_prod_erase _ _ hm, e]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine le_trans (prod_le_prod (g := fun _ => Z) (fun _ _ => sq_nonneg _)
        (fun _ _ => hz _)) (le_of_eq ?_)
      have e2 : k - 1 - 1 = k - 2 := by omega
      rw [prod_const, card_erase_of_mem hm, card_range, e2]
    set c' : ℕ → ZMod L := fun j => c - (k : ZMod L) + 1 + 2 * (j : ZMod L) with hc'
    have htel : t (c + (k : ZMod L)) ^ 2 - t (c - (k : ZMod L)) ^ 2
        = ∑ j ∈ range k, (t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2) := by
      have e : ∀ j : ℕ, t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2
          = t (c - (k : ZMod L) + 2 * ((j + 1 : ℕ) : ZMod L)) ^ 2
            - t (c - (k : ZMod L) + 2 * (j : ZMod L)) ^ 2 := by
        intro j
        have e1 : c' j + 1 = c - (k : ZMod L) + 2 * ((j + 1 : ℕ) : ZMod L) := by
          simp only [hc']
          push_cast
          ring
        have e2 : c' j - 1 = c - (k : ZMod L) + 2 * (j : ZMod L) := by
          simp only [hc']
          ring
        rw [e1, e2]
      simp only [e]
      rw [sum_range_sub (fun j : ℕ => t (c - (k : ZMod L) + 2 * (j : ZMod L)) ^ 2)]
      have e3 : c - (k : ZMod L) + 2 * (k : ZMod L) = c + k := by ring
      simp [e3]
    have hweak : ∀ j, ¬ S (c' j) := fun j hj => hs ((S_even S h.alt _ j).1 hj)
    have hdist : ∀ j ∈ range k, |t (c - (q : ZMod L)) ^ 2 - t (c' j) ^ 2| ≤ Sig t / xl := by
      intro j hj
      rw [mem_range] at hj
      by_cases hcase : k ≤ q + 1 + 2 * j
      · obtain ⟨d, hd⟩ : ∃ d, d + k = q + 1 + 2 * j := ⟨q + 1 + 2 * j - k, by omega⟩
        have hdz : (d : ZMod L) + k = q + 1 + 2 * j := by
          have := congrArg (Nat.cast : ℕ → ZMod L) hd
          push_cast at this
          exact this
        have hcd : c' j = c - (q : ZMod L) + d := by
          simp only [hc']
          linear_combination -hdz
        rcases Nat.even_or_odd' d with ⟨r, hr | hr⟩
        · have e : c' j = c - (q : ZMod L) + 2 * (r : ZMod L) := by
            rw [hcd, hr]
            push_cast
            ring
          rw [abs_sub_comm, e]
          exact weak_diff hxl h _ hp r (by omega)
        · have e : c' j = c - (q : ZMod L) + 2 * (r : ZMod L) + 1 := by
            rw [hcd, hr]
            push_cast
            ring
          exact absurd (e ▸ (S_odd S h.alt _ r).2 hp) (hweak j)
      · obtain ⟨d, hd⟩ : ∃ d, d + (q + 1 + 2 * j) = k := ⟨k - (q + 1 + 2 * j), by omega⟩
        have hdz : (d : ZMod L) + (q + 1 + 2 * j) = k := by
          have := congrArg (Nat.cast : ℕ → ZMod L) hd
          push_cast at this
          exact this
        have hcd : c - (q : ZMod L) = c' j + d := by
          simp only [hc']
          linear_combination -hdz
        rcases Nat.even_or_odd' d with ⟨r, hr | hr⟩
        · have e : c - (q : ZMod L) = c' j + 2 * (r : ZMod L) := by
            rw [hcd, hr]
            push_cast
            ring
          rw [e]
          exact weak_diff hxl h _ (hweak j) r (by omega)
        · have e : c - (q : ZMod L) = c' j + 2 * (r : ZMod L) + 1 := by
            rw [hcd, hr]
            push_cast
            ring
          exact absurd (e ▸ (S_odd S h.alt _ r).2 (hweak j)) hp
    have hterm : ∀ j ∈ range k,
        t (c - (q : ZMod L)) ^ 2 * |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2|
          ≤ xu * |ee t (c' j)| + Z * (Sig t * (1 / xl)) := by
      intro j hj
      have hD : |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2| ≤ Z := by
        rw [abs_le]
        constructor
        · linarith [hz (c' j - 1), sq_nonneg (t (c' j + 1))]
        · linarith [hz (c' j + 1), sq_nonneg (t (c' j - 1))]
      have hfirst : t (c' j) ^ 2 * |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2|
          ≤ xu * |ee t (c' j)| := by
        have e : t (c' j) ^ 2 * |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2|
            = t (c' j) * |ee t (c' j)| := by
          rw [ee, abs_mul, abs_of_nonneg (ht (c' j)).1]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (ht _).2 (abs_nonneg _)
      have hsecond : (t (c - (q : ZMod L)) ^ 2 - t (c' j) ^ 2)
            * |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2| ≤ (Sig t / xl) * Z :=
        mul_le_mul ((le_abs_self _).trans (hdist j hj)) hD (abs_nonneg _) (by positivity)
      rw [mul_one_div]
      linear_combination hfirst + hsecond
    have hsumD : |t (c + (k : ZMod L)) ^ 2 - t (c - (k : ZMod L)) ^ 2|
        ≤ ∑ j ∈ range k, |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2| := by
      rw [htel]
      exact abs_sum_le_sum_abs _ _
    have hee : ∑ j ∈ range k, |ee t (c' j)| ≤ Sig t := by
      have := sum_dist (fun j => |ee t j|) (fun _ => abs_nonneg _) (c - (k : ZMod L)) k
        (by omega)
      exact this
    have hmain : |t (c + (k : ZMod L)) ^ 2 - t (c - (k : ZMod L)) ^ 2| * P
        ≤ Z ^ (k - 2) * (xu * Sig t + (k : ℝ) * (Z * (Sig t * (1 / xl)))) := by
      have h1 := mul_le_mul hsumD hPle hP0 (sum_nonneg fun _ _ => abs_nonneg _)
      refine h1.trans ?_
      have e : (∑ j ∈ range k, |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2|)
            * (t (c - (q : ZMod L)) ^ 2 * Z ^ (k - 2))
          = Z ^ (k - 2) * ∑ j ∈ range k,
              t (c - (q : ZMod L)) ^ 2 * |t (c' j + 1) ^ 2 - t (c' j - 1) ^ 2| := by
        rw [← mul_sum]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_le_sum hterm).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hee hxu.le) le_rfl
    have hα : Z ^ (k - 2) * xu ≤ (1 + Z) ^ k := by
      have hxuZ : xu ≤ 1 + Z := by
        rw [hZ]
        nlinarith [sq_nonneg (xu - 1)]
      have a1 : Z ^ (k - 2) * xu ≤ (1 + Z) ^ (k - 2) * (1 + Z) :=
        mul_le_mul (pow_le_pow_left₀ hZ0 (by linarith) _) hxuZ hxu.le (by positivity)
      rw [← pow_succ] at a1
      exact a1.trans (pow_le_pow_right₀ h1Z (by omega))
    have hβ : Z ^ (k - 2) * Z ≤ (1 + Z) ^ k := by
      rw [← pow_succ]
      exact (pow_le_pow_left₀ hZ0 (by linarith) _).trans (pow_le_pow_right₀ h1Z (by omega))
    have h3 := hfin _ _ (by positivity) hα (by positivity) hβ
    refine hmain.trans (le_trans (le_of_eq ?_) h3)
    ring

/-- The bound at a single bond. -/
lemma site {xl xu y1 : ℝ} (hxl : 0 < xl) (hlu : xl ≤ xu) (hy : y1 ≤ xu) {S : ZMod L → Prop}
    {t : ZMod L → ℝ} (h : Localised xl xu y1 S t) (c : ZMod L) (n : ℕ) (hn : 2 * n = L)
    (hn2 : 2 ≤ n) (w : ℝ) (hw : 1 ≤ w) (hwZ : 1 + xu ^ 2 ≤ w ^ 2) :
    |ee t c| / (8 * w ^ 3)
        - xu * (1 + 1 / xl) * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5
      ≤ t c * |cf w (pathR t c) - cf w (pathL t c)| := by
  have hxu : 0 < xu := hxl.trans_le hlu
  have hw0 : 0 < w := by linarith
  have ht : ∀ j, 0 ≤ t j ∧ t j ≤ xu := by
    intro j
    by_cases hj : S j
    · exact ⟨hxl.le.trans (h.strong j hj).1, (h.strong j hj).2⟩
    · exact ⟨(h.weak j hj).1, (h.weak j hj).2.trans hy⟩
  have hz : ∀ j, t j ^ 2 ≤ xu ^ 2 := fun j => pow_le_pow_left₀ (ht j).1 (ht j).2 2
  have hSig := Sig_nonneg t
  set a : ℕ → ℝ := fun i => t (c + ((i + 1 : ℕ) : ZMod L)) ^ 2 with ha
  set b : ℕ → ℝ := fun i => t (c - ((i + 1 : ℕ) : ZMod L)) ^ 2 with hb
  obtain ⟨N, hN⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hlen : L / 2 - 1 = N + 1 := by omega
  have eR : cf w (pathR t c) = G w a (N + 1) := by
    rw [pathR, hlen]
    rfl
  have eL : cf w (pathL t c) = G w b (N + 1) := by
    rw [pathL, hlen]
    rfl
  have hG := G_diff_ge (Z := xu ^ 2) hw0 (by linarith) N a b (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (fun _ => hz _) (fun _ => hz _)
  set x := (1 + xu ^ 2) / w ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    exact hwZ
  set C0 := 1 + 1 / xl with hC0
  have hC00 : 0 ≤ C0 := by positivity
  -- the higher terms
  have hhigh : b 0 / w ^ 2 * U w (fun i => a (i + 1)) (fun i => b (i + 1)) N
      ≤ C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5 := by
    have hterm : ∀ m ∈ range N,
        b 0 / w ^ 2 * (|a (m + 1) - b (m + 1)| * (∏ i ∈ range m, b (i + 1)) / w ^ (2 * m + 3))
          ≤ C0 * Sig t / w * ((n : ℝ) * x ^ 2) := by
      intro m hm
      rw [mem_range] at hm
      have hs := star hxl hlu hy h c (m + 2) (by omega) (by omega)
      have e0 : m + 2 - 1 = m + 1 := by omega
      rw [e0, prod_range_succ'] at hs
      have hs' : |a (m + 1) - b (m + 1)| * ((∏ i ∈ range m, b (i + 1)) * b 0)
          ≤ ((m + 2 : ℕ) : ℝ) * C0 * (1 + xu ^ 2) ^ (m + 2) * Sig t := hs
      have e1 : b 0 / w ^ 2 * (|a (m + 1) - b (m + 1)| * (∏ i ∈ range m, b (i + 1))
              / w ^ (2 * m + 3))
          = |a (m + 1) - b (m + 1)| * ((∏ i ∈ range m, b (i + 1)) * b 0)
              / w ^ (2 * m + 5) := by
        have : w ^ (2 * m + 5) = w ^ 2 * w ^ (2 * m + 3) := by
          rw [← pow_add]
          congr 1
          omega
        rw [this]
        field_simp
      have e2 : ((m + 2 : ℕ) : ℝ) * C0 * (1 + xu ^ 2) ^ (m + 2) * Sig t / w ^ (2 * m + 5)
          = C0 * Sig t / w * (((m + 2 : ℕ) : ℝ) * x ^ (m + 2)) := by
        have : w ^ (2 * m + 5) = w * (w ^ 2) ^ (m + 2) := by
          rw [← pow_mul, ← pow_succ']
          congr 1
        rw [this, hx, div_pow]
        field_simp
      rw [e1]
      refine (div_le_div_of_nonneg_right hs' (by positivity)).trans ?_
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (by exact_mod_cast (by omega : m + 2 ≤ n))
        (pow_le_pow_of_le_one hx0 hx1 (by omega)) (by positivity) (by positivity)
    unfold U
    rw [mul_sum]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    have e3 : C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5
        = (n : ℝ) * (C0 * Sig t / w * ((n : ℝ) * x ^ 2)) := by
      rw [hx]
      field_simp
    rw [e3]
    exact mul_le_mul_of_nonneg_right hNn (by positivity)
  have h0 : |a 0 - b 0| = |t (c + 1) ^ 2 - t (c - 1) ^ 2| := by
    simp [ha, hb]
  have hee : |ee t c| = t c * |a 0 - b 0| := by
    rw [h0, ee, abs_mul, abs_of_nonneg (ht c).1]
  rw [eR, eL]
  have hmain : |a 0 - b 0| / (8 * w ^ 3)
      - C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5
      ≤ |G w a (N + 1) - G w b (N + 1)| := by linarith
  have h1 := mul_le_mul_of_nonneg_left hmain (ht c).1
  refine le_trans ?_ h1
  have hE : 0 ≤ C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5 := by positivity
  have h2 := mul_le_mul_of_nonneg_right (ht c).2 hE
  have e4 : xu * C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5
      = xu * (C0 * (1 + xu ^ 2) ^ 2 * (n : ℝ) ^ 2 * Sig t / w ^ 5) := by ring
  have e5 : |ee t c| / (8 * w ^ 3) = t c * (|a 0 - b 0| / (8 * w ^ 3)) := by
    rw [hee]
    ring
  rw [e4, e5, mul_sub]
  linarith

end P7

theorem part7 : Gain := by
  intro xl xu hxl hlu
  have hxu : 0 < xu := hxl.trans_le hlu
  set C1 := xu * (1 + 1 / xl) * (1 + xu ^ 2) ^ 2 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * C1 + (1 + xu ^ 2))
  refine ⟨M, fun L _ hL h4 y1 S t hy h w hw1 _ => ?_⟩
  have hL0 : L ≠ 0 := NeZero.ne L
  have hL4 : 4 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) h4
  obtain ⟨n, hn⟩ : ∃ n, 2 * n = L := ⟨L / 2, by omega⟩
  have hLr : 4 * C1 + (1 + xu ^ 2) ≤ (L : ℝ) := hM.trans (by exact_mod_cast hL)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hxu2 : 0 ≤ xu ^ 2 := sq_nonneg _
  have hwL : (L : ℝ) ≤ w := hLsq.trans hw1
  have hw : 1 ≤ w := hL1.trans hwL
  have hw0 : 0 < w := by linarith
  have hwZ : 1 + xu ^ 2 ≤ w ^ 2 := by
    have : w ≤ w ^ 2 := by nlinarith
    linarith
  set S' := P7.Sig t with hS'
  set E := C1 * (n : ℝ) ^ 2 * S' / w ^ 5 with hE
  have hS0 : 0 ≤ S' := P7.Sig_nonneg t
  have hE0 : 0 ≤ E := by positivity
  have hQ : Qsum t = ∑ c, |P7.ee t c| ^ 2 := by
    unfold Qsum
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sq_abs, P7.ee, mul_pow]
  have hQ0 : 0 ≤ Qsum t := by
    rw [hQ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsite : ∀ c ∈ (Finset.univ : Finset (ZMod L)),
      |P7.ee t c| ^ 2 * (1 / (128 * w ^ 6)) - E ^ 2
        ≤ t c ^ 2 * (cf w (pathR t c) - cf w (pathL t c)) ^ 2 := by
    intro c _
    have hs := P7.site hxl hlu hy h c n hn (by omega) w hw hwZ
    set Y := t c * |cf w (pathR t c) - cf w (pathL t c)| with hY
    have hY2 : t c ^ 2 * (cf w (pathR t c) - cf w (pathL t c)) ^ 2 = Y ^ 2 := by
      rw [hY, mul_pow, sq_abs]
    set A := |P7.ee t c| / (8 * w ^ 3) with hA
    have hA0 : 0 ≤ A := by positivity
    have hs' : A ≤ Y + E := by
      have : A - E ≤ Y := hs
      linarith
    have hsq : A ^ 2 ≤ (Y + E) ^ 2 := pow_le_pow_left₀ hA0 hs' 2
    have eA : |P7.ee t c| ^ 2 * (1 / (128 * w ^ 6)) = A ^ 2 / 2 := by
      rw [hA]
      field_simp
      ring
    rw [hY2, eA]
    nlinarith [sq_nonneg (Y - E)]
  have hsum := Finset.sum_le_sum hsite
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hQ, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hSQ : S' ^ 2 ≤ (L : ℝ) * Qsum t := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod L)))
      (f := fun c => |P7.ee t c|)
    rw [Finset.card_univ, ZMod.card, ← hQ] at this
    exact this
  have hnum : 256 * (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ) ^ 2) ≤ w ^ 4 := by
    have hnL : (L : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hn.symm
    have h16 : 256 * (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ) ^ 2)
        = (4 * C1) ^ 2 * (L : ℝ) ^ 6 := by
      rw [hnL]
      ring
    have hC : (4 * C1) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h8 : ((L : ℝ) ^ 2) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by positivity) hw1 4
    have h9 := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 6)
    rw [h16]
    refine h9.trans (le_trans (le_of_eq ?_) h8)
    ring
  have herr : (L : ℝ) * E ^ 2 ≤ Qsum t / (256 * w ^ 6) := by
    have e1 : (L : ℝ) * E ^ 2 = (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ)) * S' ^ 2 / w ^ 10 := by
      rw [hE]
      field_simp
    have h1 : (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ)) * S' ^ 2
        ≤ (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ) ^ 2) * Qsum t := by
      refine (mul_le_mul_of_nonneg_left hSQ (by positivity)).trans (le_of_eq ?_)
      ring
    have h2 := mul_le_mul_of_nonneg_right hnum hQ0
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (C1 ^ 2 * (n : ℝ) ^ 4 * (L : ℝ)) * S' ^ 2 * 256 ≤ w ^ 4 * Qsum t := by
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ w ^ 6)
    refine le_trans (le_of_eq ?_) (le_trans h4 (le_of_eq ?_))
    · ring
    · ring
  have e2 : Qsum t * (1 / (128 * w ^ 6))
      = Qsum t / (256 * w ^ 6) + Qsum t / (256 * w ^ 6) := by
    field_simp
    ring
  linarith

end Ann

end

section

namespace Ann.P8

open Real

/-- Elementary lower bound for the logarithm on `[1/2, ∞)`. -/
theorem log_quad {u : ℝ} (hu : 1 / 2 ≤ u) : (u - 1) - 2 * (u - 1) ^ 2 ≤ log u := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 - u⁻¹ ≤ log u := one_sub_inv_le_log_of_pos hu0
  refine le_trans ?_ h1
  have h2 : (1 - u⁻¹) - ((u - 1) - 2 * (u - 1) ^ 2) = (u - 1) ^ 2 * ((2 * u - 1) / u) := by
    field_simp
    ring
  have h3 : 0 ≤ (u - 1) ^ 2 * ((2 * u - 1) / u) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) hu0.le)
  linarith

theorem neg_log_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) : -log (1 - v) ≤ 2 * v := by
  have hp : (0:ℝ) < 1 - v := by linarith
  have h2 : 1 - (1 - v)⁻¹ ≤ log (1 - v) := one_sub_inv_le_log_of_pos hp
  have h3 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  linarith

/-- The log lemma of section 8. -/
theorem log_lemma {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1 / 2) (Δ : ℝ) (hΔ : ∀ i k, a k - a i ≤ Δ) :
    (∑ i, -log (1 - a i ^ 2)) / (Fintype.card ι : ℝ)
        + log (1 - (∏ i, a i ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹))
      ≤ 10 * Δ ^ 2 := by
  obtain ⟨iM, -, hM⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨im, -, hm⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hM' : ∀ i, a i ≤ a iM := fun i => hM i (Finset.mem_univ _)
  have hm' : ∀ i, a im ≤ a i := fun i => hm i (Finset.mem_univ _)
  set M := a iM with hMdef
  set μ := a im with hμdef
  have hμ0 : 0 ≤ μ := h0 _
  have hM1 : M ≤ 1 / 2 := h1 _
  have hμM : μ ≤ M := hm' iM
  have hd : M - μ ≤ Δ := hΔ im iM
  have hd2 : (M - μ) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsumc : ∀ c : ℝ, (∑ _i : ι, c) = (Fintype.card ι : ℝ) * c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have havg_le : ∀ (g : ι → ℝ) (c : ℝ), (∀ i, g i ≤ c) → (∑ i, g i) / (Fintype.card ι : ℝ) ≤ c := by
    intro g c hg
    rw [div_le_iff₀ hN, mul_comm, ← hsumc]
    exact Finset.sum_le_sum fun i _ => hg i
  have hle_avg : ∀ (g : ι → ℝ) (c : ℝ), (∀ i, c ≤ g i) → c ≤ (∑ i, g i) / (Fintype.card ι : ℝ) := by
    intro g c hg
    rw [le_div_iff₀ hN, mul_comm, ← hsumc]
    exact Finset.sum_le_sum fun i _ => hg i
  have hv : ∀ i, a i ^ 2 ≤ M ^ 2 := fun i => pow_le_pow_left₀ (h0 i) (hM' i) 2
  have hM2 : M ^ 2 ≤ 1 / 4 := by nlinarith [h0 iM]
  set G := (∏ i, a i ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹) with hGdef
  have hG0 : 0 ≤ G := rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _
  rcases le_or_gt μ (M / 2) with hcase | hcase
  · have hGle : G ≤ M ^ 2 := by
      have hp : (∏ i, a i ^ 2) ≤ (M ^ 2) ^ (Fintype.card ι) := by
        have := Finset.prod_le_prod (s := Finset.univ) (f := fun i => a i ^ 2)
          (g := fun _ => M ^ 2) (fun i _ => sq_nonneg _) (fun i _ => hv i)
        simpa [Finset.prod_const, Finset.card_univ] using this
      have := rpow_le_rpow (Finset.prod_nonneg fun i _ => sq_nonneg (a i)) hp
        (inv_nonneg.mpr hN.le)
      rwa [pow_rpow_inv_natCast (sq_nonneg M) Fintype.card_ne_zero] at this
    have hlog : log (1 - G) ≤ 0 := log_nonpos (by linarith) (by linarith)
    have hav : (∑ i, -log (1 - a i ^ 2)) / (Fintype.card ι : ℝ) ≤ 2 * M ^ 2 := by
      refine havg_le _ _ fun i => ?_
      have := neg_log_le (sq_nonneg (a i)) (le_trans (hv i) hM2)
      linarith [hv i]
    have : M ^ 2 ≤ 4 * (M - μ) ^ 2 := by nlinarith
    linarith [sq_nonneg Δ]
  · have hμpos : 0 < μ := by linarith [h0 iM]
    have hapos : ∀ i, 0 < a i := fun i => lt_of_lt_of_le hμpos (hm' i)
    have hvpos : ∀ i, 0 < a i ^ 2 := fun i => pow_pos (hapos i) 2
    have hPpos : 0 < ∏ i, a i ^ 2 := Finset.prod_pos fun i _ => hvpos i
    set ℓ := (∑ i, log (a i)) / (Fintype.card ι : ℝ) with hℓ
    have hGexp : G = exp (2 * ℓ) := by
      rw [hGdef, rpow_def_of_pos hPpos, log_prod fun i _ => (hvpos i).ne']
      congr 1
      have : (∑ i, log (a i ^ 2)) = 2 * ∑ i, log (a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [log_pow]
        norm_num
      rw [this, hℓ]
      ring
    have hGlo : μ ^ 2 ≤ G := by
      have h : log μ ≤ ℓ := hle_avg _ _ fun i => log_le_log hμpos (hm' i)
      have : exp (2 * log μ) = μ ^ 2 := by
        rw [two_mul, exp_add, exp_log hμpos]
        ring
      rw [hGexp, ← this]
      exact exp_le_exp.mpr (by linarith)
    have hGhi : G ≤ M ^ 2 := by
      have hMpos : 0 < M := lt_of_lt_of_le hμpos hμM
      have h : ℓ ≤ log M := havg_le _ _ fun i => log_le_log (hapos i) (hM' i)
      have : exp (2 * log M) = M ^ 2 := by
        rw [two_mul, exp_add, exp_log hMpos]
        ring
      rw [hGexp, ← this]
      exact exp_le_exp.mpr (by linarith)
    set b := (∑ i, a i) / (Fintype.card ι : ℝ) with hb
    set V := (∑ i, (a i - b) ^ 2) / (Fintype.card ι : ℝ) with hV
    have hbhi : b ≤ M := havg_le _ _ hM'
    have hblo : μ ≤ b := hle_avg _ _ hm'
    have hbpos : 0 < b := lt_of_lt_of_le hμpos hblo
    have hsumdev : (∑ i, (a i - b)) = 0 := by
      rw [Finset.sum_sub_distrib, hsumc, hb]
      field_simp
      ring
    have hsumV : (∑ i, (a i - b) ^ 2) = (Fintype.card ι : ℝ) * V := by
      rw [hV]
      field_simp
    have hVd : V ≤ (M - μ) ^ 2 := by
      refine havg_le _ _ fun i => ?_
      refine sq_le_sq' ?_ ?_
      · linarith [hm' i]
      · linarith [hM' i]
    have hℓlo : log b - 2 * V / b ^ 2 ≤ ℓ := by
      have hpt : ∀ i, log b + (a i - b) / b - 2 * ((a i - b) ^ 2 / b ^ 2) ≤ log (a i) := by
        intro i
        have hu : 1 / 2 ≤ a i / b := by
          rw [le_div_iff₀ hbpos]
          linarith [hm' i]
        have h := log_quad hu
        rw [log_div (hapos i).ne' hbpos.ne'] at h
        have e : a i / b - 1 = (a i - b) / b := by
          field_simp
        rw [e, div_pow] at h
        linarith
      have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_div, hsumdev, hsumc, hsumV] at hs
      rw [hℓ, le_div_iff₀ hN]
      refine le_trans (le_of_eq ?_) hs
      ring
    have hGb : b ^ 2 - 4 * V ≤ G := by
      have h1' : exp (2 * log b + (-(4 * V / b ^ 2))) ≤ G := by
        rw [hGexp]
        refine exp_le_exp.mpr ?_
        have e : 4 * V / b ^ 2 = 2 * (2 * V / b ^ 2) := by ring
        linarith
      have e2 : exp (2 * log b) = b ^ 2 := by
        rw [two_mul, exp_add, exp_log hbpos]
        ring
      rw [exp_add, e2] at h1'
      have h2 : 1 - 4 * V / b ^ 2 ≤ exp (-(4 * V / b ^ 2)) := by
        have := add_one_le_exp (-(4 * V / b ^ 2))
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
      have e3 : b ^ 2 * (1 - 4 * V / b ^ 2) = b ^ 2 - 4 * V := by
        field_simp
      linarith
    have hAM : (∑ i, a i ^ 2) / (Fintype.card ι : ℝ) = b ^ 2 + V := by
      have e : ∀ i, a i ^ 2 = (a i - b) ^ 2 + 2 * b * (a i - b) + b ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsumdev, hsumc, hsumV]
      field_simp
      ring
    have hG1 : G ≤ 1 / 4 := le_trans hGhi hM2
    have h1G : (0:ℝ) < 1 - G := by linarith
    have hpt : ∀ i, -log (1 - a i ^ 2) + log (1 - G)
        ≤ (a i ^ 2 - G) * (1 - G)⁻¹ + 16 / 9 * (M - μ) ^ 2 := by
      intro i
      have hvi : a i ^ 2 ≤ 1 / 4 := le_trans (hv i) hM2
      have h1v : (0:ℝ) < 1 - a i ^ 2 := by linarith
      have h := log_le_sub_one_of_pos (div_pos h1G h1v)
      rw [log_div h1G.ne' h1v.ne'] at h
      have e : (1 - G) / (1 - a i ^ 2) - 1
          = (a i ^ 2 - G) * (1 - G)⁻¹ + (a i ^ 2 - G) ^ 2 / ((1 - a i ^ 2) * (1 - G)) := by
        have h1 := h1G.ne'
        have h2 := h1v.ne'
        field_simp
        ring
      have hlo : μ ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ hμ0 (hm' i) 2
      have hsq : M ^ 2 - μ ^ 2 ≤ M - μ := by nlinarith
      have habs : (a i ^ 2 - G) ^ 2 ≤ (M - μ) ^ 2 := by
        refine sq_le_sq' ?_ ?_
        · linarith [hv i]
        · linarith [hv i]
      have hden : (9:ℝ) / 16 ≤ (1 - a i ^ 2) * (1 - G) := by
        have := mul_le_mul (show (3:ℝ) / 4 ≤ 1 - a i ^ 2 by linarith)
          (show (3:ℝ) / 4 ≤ 1 - G by linarith) (by norm_num) h1v.le
        linarith
      have hfrac : (a i ^ 2 - G) ^ 2 / ((1 - a i ^ 2) * (1 - G)) ≤ 16 / 9 * (M - μ) ^ 2 := by
        rw [div_le_iff₀ (mul_pos h1v h1G)]
        have := mul_le_mul_of_nonneg_left hden
          (show 0 ≤ 16 / 9 * (M - μ) ^ 2 by positivity)
        linarith
      linarith
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hsumc, hsumc, hsumc] at hs
    have hS2 : (∑ i, a i ^ 2) = (Fintype.card ι : ℝ) * (b ^ 2 + V) := by
      rw [← hAM]
      field_simp
    rw [hS2] at hs
    have hmain : (∑ i, -log (1 - a i ^ 2)) / (Fintype.card ι : ℝ) + log (1 - G)
        ≤ (b ^ 2 + V - G) * (1 - G)⁻¹ + 16 / 9 * (M - μ) ^ 2 := by
      have e : (∑ i, -log (1 - a i ^ 2)) / (Fintype.card ι : ℝ) + log (1 - G)
          = ((∑ i, -log (1 - a i ^ 2)) + (Fintype.card ι : ℝ) * log (1 - G))
            / (Fintype.card ι : ℝ) := by
        field_simp
      rw [e, div_le_iff₀ hN]
      refine le_trans hs (le_of_eq ?_)
      ring
    have hinv : (1 - G)⁻¹ ≤ 4 / 3 := by
      rw [inv_eq_one_div, div_le_iff₀ h1G]
      linarith
    have hV0 : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hN.le
    have h5 : (b ^ 2 + V - G) * (1 - G)⁻¹ ≤ 5 * V * (4 / 3) := by
      refine le_trans (mul_le_mul_of_nonneg_right (show b ^ 2 + V - G ≤ 5 * V by linarith)
        (inv_nonneg.mpr h1G.le)) ?_
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    linarith [sq_nonneg Δ]

end Ann.P8

end

section

namespace Ann.P8

open Real

theorem lamP_comm (w x y : ℝ) : lamP w x y = lamP w y x := by
  unfold lamP
  have h1 : w ^ 2 + x ^ 2 + y ^ 2 = w ^ 2 + y ^ 2 + x ^ 2 := by ring
  rw [h1, mul_comm x y]

theorem pairA_comm (m : ℕ) (w x y : ℝ) : pairA m w x y = pairA m w y x := by
  unfold pairA lamM
  rw [lamP_comm w x y, mul_comm x y]
  have h1 : w ^ 2 + x ^ 2 + y ^ 2 = w ^ 2 + y ^ 2 + x ^ 2 := by ring
  rw [h1]

theorem disc_eq (w x y : ℝ) : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2
    = (w ^ 2 + x ^ 2 - y ^ 2) ^ 2 + (2 * w * y) ^ 2 := by ring

theorem lam_mul (w x y : ℝ) : lamP w x y * lamM w x y = (x * y) ^ 2 := by
  have h : 0 ≤ (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by
    rw [disc_eq]; positivity
  have hs := sq_sqrt h
  unfold lamM lamP
  linear_combination (-1 / 4 : ℝ) * hs

theorem le_lamP (w x y : ℝ) : w ^ 2 + x ^ 2 ≤ lamP w x y := by
  have h : w ^ 2 + x ^ 2 - y ^ 2 ≤ √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [disc_eq]
    nlinarith [sq_nonneg (2 * w * y)]
  unfold lamP
  linarith

theorem sqrt_lip (u u' v : ℝ) : |√(u ^ 2 + v ^ 2) - √(u' ^ 2 + v ^ 2)| ≤ |u - u'| := by
  have h : ∀ s : ℝ, √(s ^ 2 + v ^ 2) = ‖(⟨s, v⟩ : ℂ)‖ := by
    intro s
    rw [Complex.norm_def, Complex.normSq_mk]
    ring_nf
  rw [h u, h u']
  refine le_trans (abs_norm_sub_norm_le _ _) (le_of_eq ?_)
  have e : (⟨u, v⟩ : ℂ) - ⟨u', v⟩ = ((u - u' : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem lamP_lip (w x x' y : ℝ) : |lamP w x y - lamP w x' y| ≤ |x ^ 2 - x' ^ 2| := by
  have h := sqrt_lip (w ^ 2 + x ^ 2 - y ^ 2) (w ^ 2 + x' ^ 2 - y ^ 2) (2 * w * y)
  rw [← disc_eq, ← disc_eq] at h
  have e : w ^ 2 + x ^ 2 - y ^ 2 - (w ^ 2 + x' ^ 2 - y ^ 2) = x ^ 2 - x' ^ 2 := by ring
  rw [e] at h
  unfold lamP
  rw [abs_le] at h ⊢
  have h1 := le_abs_self (x ^ 2 - x' ^ 2)
  have h2 := neg_abs_le (x ^ 2 - x' ^ 2)
  constructor <;> linarith [h.1, h.2]

/-- `pairA` as a function of `v = (x y / lamP)^m`. -/
theorem pairA_eq (m : ℕ) {w x y : ℝ} (hw : 0 < w) :
    pairA m w x y = 2 * (y * (x / lamP w x y)) ^ m / (1 + ((y * (x / lamP w x y)) ^ m) ^ 2) := by
  have hl : 0 < lamP w x y := lt_of_lt_of_le (by positivity) (le_lamP w x y)
  have hM : lamM w x y = (x * y) ^ 2 / lamP w x y := by
    rw [eq_div_iff hl.ne', mul_comm, lam_mul]
  unfold pairA
  rw [hM]
  generalize lamP w x y = l at hl ⊢
  have hlm : l ^ m ≠ 0 := pow_ne_zero _ hl.ne'
  have e1 : (x * y) ^ m = (y * (x / l)) ^ m * l ^ m := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : ((x * y) ^ 2 / l) ^ m = ((y * (x / l)) ^ m) ^ 2 * l ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
    congr 1
    field_simp
  rw [e1, e2]
  generalize (y * (x / l)) ^ m = v
  have hv : (1 + v ^ 2) ≠ 0 := by positivity
  have hden : l ^ m + v ^ 2 * l ^ m ≠ 0 := by
    have : l ^ m + v ^ 2 * l ^ m = (1 + v ^ 2) * l ^ m := by ring
    rw [this]
    exact mul_ne_zero hv hlm
  rw [div_eq_div_iff hden hv]
  ring

theorem h_lip {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |2 * u / (1 + u ^ 2) - 2 * v / (1 + v ^ 2)| ≤ 2 * |u - v| := by
  have e : 2 * u / (1 + u ^ 2) - 2 * v / (1 + v ^ 2)
      = 2 * (u - v) * ((1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2))) := by
    have h1 : (1 + u ^ 2) ≠ 0 := by positivity
    have h2 : (1 + v ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have huv : u * v ≤ 1 := by
    have := mul_le_mul hu1 hv1 hv zero_le_one
    linarith
  have huv0 : 0 ≤ u * v := mul_nonneg hu hv
  have hden : (1:ℝ) ≤ (1 + u ^ 2) * (1 + v ^ 2) := by
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  have hf0 : 0 ≤ (1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2)) :=
    div_nonneg (by linarith) (by positivity)
  have hf1 : (1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [e, abs_mul, abs_of_nonneg hf0, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) hf1

/-- `x / lamP` is at most `xu / (w^2 + xl^2)` for a strong bond `x`. -/
theorem q_le {w x y xl xu : ℝ} (hw : 0 < w) (hxl : 0 < xl) (h1 : xl ≤ x) (h2 : x ≤ xu) :
    x / lamP w x y ≤ xu / (w ^ 2 + xl ^ 2) := by
  have hx : 0 ≤ x := by linarith
  have hD : 0 < w ^ 2 + xl ^ 2 := by positivity
  have hE : 0 < w ^ 2 + x ^ 2 := by positivity
  refine le_trans (div_le_div_of_nonneg_left hx hE (le_lamP w x y)) ?_
  rw [div_le_div_iff₀ hE hD]
  have a1 : x * w ^ 2 ≤ xu * w ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have a2 : x * xl ^ 2 ≤ xu * x ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxl.le h1 2) hx)
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  nlinarith

/-- Change of the strong bond. -/
theorem strong_change {w x x' y xl xu y1 rr : ℝ} (k : ℕ) (hw : 0 < w) (hxl : 0 < xl)
    (hx : xl ≤ x) (hxu : x ≤ xu) (hx' : xl ≤ x') (hxu' : x' ≤ xu) (hy : 0 ≤ y) (hy1 : y ≤ y1)
    (hrr : 0 ≤ rr) (hr : y1 * xu / xl ^ 2 ≤ rr) :
    |(y * (x / lamP w x y)) ^ (k + 2) - (y * (x' / lamP w x' y)) ^ (k + 2)|
      ≤ ((k + 2 : ℕ) : ℝ) * rr ^ k * ((1 / (2 * xl) + xu / xl ^ 2) * xu * y1)
        * (y * |x ^ 2 - x' ^ 2|) / (w ^ 2 + xl ^ 2) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hxl hx
  have hx0' : 0 < x' := lt_of_lt_of_le hxl hx'
  have hxu0 : 0 ≤ xu := le_trans hx0.le hxu
  have hy10 : 0 ≤ y1 := le_trans hy hy1
  set D := w ^ 2 + xl ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hxlD : xl ^ 2 ≤ D := by nlinarith
  set l := lamP w x y with hl
  set l' := lamP w x' y with hl'
  have hlD : D ≤ l := le_trans (by nlinarith [pow_le_pow_left₀ hxl.le hx 2]) (le_lamP w x y)
  have hlD' : D ≤ l' := le_trans (by nlinarith [pow_le_pow_left₀ hxl.le hx' 2]) (le_lamP w x' y)
  have hl0 : 0 < l := lt_of_lt_of_le hD0 hlD
  have hl0' : 0 < l' := lt_of_lt_of_le hD0 hlD'
  have hq : x / l ≤ xu / D := q_le hw hxl hx hxu
  have hq' : x' / l' ≤ xu / D := q_le hw hxl hx' hxu'
  have hlip : |l - l'| ≤ |x ^ 2 - x' ^ 2| := lamP_lip w x x' y
  set X := |x ^ 2 - x' ^ 2| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hxx : |x - x'| ≤ X / (2 * xl) := by
    rw [le_div_iff₀ (by positivity), hX]
    have e : x ^ 2 - x' ^ 2 = (x - x') * (x + x') := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ x + x')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hqq : |x / l - x' / l'| ≤ (1 / (2 * xl) + xu / xl ^ 2) * X / D := by
    have e : x / l - x' / l' = (x - x') / l + (x' / l') * ((l' - l) / l) := by
      field_simp
      ring
    have t1 : |(x - x') / l| ≤ X / (2 * xl) / D := by
      rw [abs_div, abs_of_pos hl0]
      exact div_le_div₀ (by positivity) hxx hD0 hlD
    have t2 : |(x' / l') * ((l' - l) / l)| ≤ (xu / xl ^ 2) * (X / D) := by
      rw [abs_mul, abs_div (l' - l), abs_of_pos hl0, abs_of_pos (div_pos hx0' hl0'),
        abs_sub_comm]
      refine mul_le_mul (le_trans hq' ?_) (div_le_div₀ hX0 hlip hD0 hlD)
        (div_nonneg (abs_nonneg _) hl0.le) (by positivity)
      exact div_le_div_of_nonneg_left hxu0 (by positivity) hxlD
    rw [e]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add t1 t2) (le_of_eq ?_))
    ring
  have hyq : ∀ q : ℝ, q ≤ xu / D → y * q ≤ y1 * xu / D := by
    intro q hqle
    rw [mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hqle hy) (mul_le_mul_of_nonneg_right hy1
      (div_nonneg hxu0 hD0.le))
  have hyD : y1 * xu / D ≤ rr :=
    le_trans (div_le_div_of_nonneg_left (mul_nonneg hy10 hxu0) (by positivity) hxlD) hr
  have hr0 : 0 ≤ y * (x / l) := mul_nonneg hy (div_nonneg hx0.le hl0.le)
  have hr0' : 0 ≤ y * (x' / l') := mul_nonneg hy (div_nonneg hx0'.le hl0'.le)
  have hmax : max |y * (x / l)| |y * (x' / l')| ≤ y1 * xu / D := by
    rw [abs_of_nonneg hr0, abs_of_nonneg hr0']
    exact max_le (hyq _ hq) (hyq _ hq')
  have hmax0 : 0 ≤ max |y * (x / l)| |y * (x' / l')| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hpow : max |y * (x / l)| |y * (x' / l')| ^ (k + 1) ≤ rr ^ k * (y1 * xu / D) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hmax0 (le_trans hmax hyD) k) hmax hmax0
      (pow_nonneg hrr k)
  have hdiff : |y * (x / l) - y * (x' / l')| ≤ y * ((1 / (2 * xl) + xu / xl ^ 2) * X / D) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left hqq hy
  have main := abs_pow_sub_pow_le (y * (x / l)) (y * (x' / l')) (k + 2)
  have hk : k + 2 - 1 = k + 1 := by omega
  rw [hk] at main
  refine le_trans main (le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hdiff
    (Nat.cast_nonneg _)) hpow (pow_nonneg hmax0 _) ?_) (le_of_eq ?_))
  · exact mul_nonneg (le_trans (abs_nonneg _) hdiff) (Nat.cast_nonneg _)
  · ring

/-- Change of the weak bond. -/
theorem weak_change {w x y y' xl xu y1 rr : ℝ} (k : ℕ) (hw : 0 < w) (hxl : 0 < xl)
    (hx : xl ≤ x) (hxu : x ≤ xu) (hy : 0 ≤ y) (hy1 : y ≤ y1) (hy' : 0 ≤ y') (hy1' : y' ≤ y1)
    (hrr : 0 ≤ rr) (hrr1 : rr ≤ 1) (hr : y1 * xu / xl ^ 2 ≤ rr) :
    |(y * (x / lamP w x y)) ^ (k + 2) - (y' * (x / lamP w x y')) ^ (k + 2)|
      ≤ ((k + 2 : ℕ) : ℝ) * rr ^ k * (xu ^ 2 + y1 * xu)
        * |y ^ 2 - y' ^ 2| / (w ^ 2 + xl ^ 2) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hxl hx
  have hxu0 : 0 ≤ xu := le_trans hx0.le hxu
  have hy10 : 0 ≤ y1 := le_trans hy hy1
  set D := w ^ 2 + xl ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hxlD : xl ^ 2 ≤ D := by nlinarith
  set l := lamP w x y with hl
  set l' := lamP w x y' with hl'
  have hlD : D ≤ l := le_trans (by nlinarith [pow_le_pow_left₀ hxl.le hx 2]) (le_lamP w x y)
  have hlD' : D ≤ l' := le_trans (by nlinarith [pow_le_pow_left₀ hxl.le hx 2]) (le_lamP w x y')
  have hl0 : 0 < l := lt_of_lt_of_le hD0 hlD
  have hl0' : 0 < l' := lt_of_lt_of_le hD0 hlD'
  have hq : x / l ≤ xu / D := q_le hw hxl hx hxu
  have hq' : x / l' ≤ xu / D := q_le hw hxl hx hxu
  have hq0 : 0 ≤ x / l := div_nonneg hx0.le hl0.le
  have hq0' : 0 ≤ x / l' := div_nonneg hx0.le hl0'.le
  have hlip : |l - l'| ≤ |y ^ 2 - y' ^ 2| := by
    rw [hl, hl', lamP_comm w x y, lamP_comm w x y']
    exact lamP_lip w y y' x
  set Y := |y ^ 2 - y' ^ 2| with hY
  have hY0 : 0 ≤ Y := abs_nonneg _
  set σ := xu / D with hσ
  have hσ0 : 0 ≤ σ := div_nonneg hxu0 hD0.le
  have hyσ : y1 * σ ≤ rr := by
    refine le_trans (le_of_eq (by rw [hσ, mul_div_assoc])) (le_trans
      (div_le_div_of_nonneg_left (mul_nonneg hy10 hxu0) (by positivity) hxlD) hr)
  have hqq : |x / l - x / l'| ≤ σ * (Y / D) := by
    have e : x / l - x / l' = (x / l') * ((l' - l) / l) := by
      field_simp
    rw [e, abs_mul, abs_div (l' - l), abs_of_pos hl0, abs_of_nonneg hq0', abs_sub_comm]
    exact mul_le_mul hq' (div_le_div₀ hY0 hlip hD0 hlD) (div_nonneg (abs_nonneg _) hl0.le) hσ0
  set M := max y y' with hMdef
  have hyM : y ≤ M := le_max_left _ _
  have hy'M : y' ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans hy hyM
  have hMy1 : M ≤ y1 := max_le hy1 hy1'
  have hMy : M * |y - y'| ≤ Y := by
    have e : y ^ 2 - y' ^ 2 = (y - y') * (y + y') := by ring
    rw [hY, e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ y + y'), mul_comm |y - y'|]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (abs_nonneg _)
  have hk : k + 2 - 1 = k + 1 := by omega
  have t1 : |y ^ (k + 2) - y' ^ (k + 2)| * (x / l) ^ (k + 2)
      ≤ ((k + 2 : ℕ) : ℝ) * rr ^ k * Y * σ ^ 2 := by
    have h1 := abs_pow_sub_pow_le y y' (k + 2)
    rw [hk, abs_of_nonneg hy, abs_of_nonneg hy', ← hMdef] at h1
    have h2 : |y ^ (k + 2) - y' ^ (k + 2)| ≤ ((k + 2 : ℕ) : ℝ) * M ^ k * Y := by
      refine le_trans h1 (le_trans (le_of_eq (show |y - y'| * ((k + 2 : ℕ) : ℝ) * M ^ (k + 1)
        = ((k + 2 : ℕ) : ℝ) * M ^ k * (M * |y - y'|) by ring)) ?_)
      exact mul_le_mul_of_nonneg_left hMy (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _))
    have h3 : (M * (x / l)) ^ k ≤ rr ^ k :=
      pow_le_pow_left₀ (mul_nonneg hM0 hq0) (le_trans (mul_le_mul hMy1 hq hq0 hy10) hyσ) k
    have h4 : (x / l) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hq0 hq 2
    refine le_trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0 _)) ?_
    have e : ((k + 2 : ℕ) : ℝ) * M ^ k * Y * (x / l) ^ (k + 2)
        = ((k + 2 : ℕ) : ℝ) * Y * ((M * (x / l)) ^ k * (x / l) ^ 2) := by
      rw [mul_pow, pow_add (x / l) k 2]
      ring
    have e' : ((k + 2 : ℕ) : ℝ) * rr ^ k * Y * σ ^ 2
        = ((k + 2 : ℕ) : ℝ) * Y * (rr ^ k * σ ^ 2) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (pow_nonneg hq0 _) (pow_nonneg hrr _))
      (mul_nonneg (Nat.cast_nonneg _) hY0)
  have t2 : y' ^ (k + 2) * |(x / l) ^ (k + 2) - (x / l') ^ (k + 2)|
      ≤ ((k + 2 : ℕ) : ℝ) * rr ^ k * y1 * (σ * (Y / D)) := by
    have h1 := abs_pow_sub_pow_le (x / l) (x / l') (k + 2)
    rw [hk, abs_of_nonneg hq0, abs_of_nonneg hq0'] at h1
    set N := max (x / l) (x / l') with hN
    have hN0 : 0 ≤ N := le_trans hq0 (le_max_left _ _)
    have hNσ : N ≤ σ := max_le hq hq'
    have h3 : (y' * N) ^ (k + 1) ≤ rr ^ k := by
      have hle : y' * N ≤ rr := le_trans (mul_le_mul hy1' hNσ hN0 hy10) hyσ
      refine le_trans (pow_le_pow_left₀ (mul_nonneg hy' hN0) hle _) ?_
      exact pow_le_pow_of_le_one hrr hrr1 (Nat.le_succ k)
    refine le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hy' _)) ?_
    have e : y' ^ (k + 2) * (|x / l - x / l'| * ((k + 2 : ℕ) : ℝ) * N ^ (k + 1))
        = ((k + 2 : ℕ) : ℝ) * ((y' * N) ^ (k + 1) * y') * |x / l - x / l'| := by
      rw [mul_pow, pow_succ y' (k + 1)]
      ring
    have e' : ((k + 2 : ℕ) : ℝ) * rr ^ k * y1 * (σ * (Y / D))
        = ((k + 2 : ℕ) : ℝ) * (rr ^ k * y1) * (σ * (Y / D)) := by ring
    rw [e, e']
    refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h3 hy1' hy' (pow_nonneg hrr _))
      (Nat.cast_nonneg _)) hqq (abs_nonneg _) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hrr _) hy10)
  have split : (y * (x / l)) ^ (k + 2) - (y' * (x / l')) ^ (k + 2)
      = (y ^ (k + 2) - y' ^ (k + 2)) * (x / l) ^ (k + 2)
        + y' ^ (k + 2) * ((x / l) ^ (k + 2) - (x / l') ^ (k + 2)) := by
    rw [mul_pow, mul_pow]
    ring
  rw [split]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 (k + 2)),
    abs_of_nonneg (pow_nonneg hy' (k + 2))]
  refine le_trans (add_le_add t1 t2) (le_of_eq ?_)
  rw [hσ]
  field_simp

end Ann.P8

end

section

namespace Ann.P8

open Real

/-- On a cycle, any oscillation is at most the total variation. -/
theorem osc_le {L : ℕ} [NeZero L] (g : ZMod L → ℝ) (i k : ZMod L) :
    g k - g i ≤ ∑ j, |g (j + 1) - g j| := by
  set n := (k - i).val with hn
  have hnL : n ≤ L := (ZMod.val_lt _).le
  have hk : k = i + (n : ZMod L) := by
    rw [hn, ZMod.natCast_zmod_val]
    ring
  have tel : g k - g i
      = ∑ s ∈ Finset.range n, (g (i + ((s + 1 : ℕ) : ZMod L)) - g (i + (s : ZMod L))) := by
    rw [Finset.sum_range_sub (fun s : ℕ => g (i + (s : ZMod L))), hk]
    simp
  have inj : Set.InjOn (fun s : ℕ => i + (s : ZMod L)) (Finset.range n) := by
    intro a ha b hb h
    have ha' : a < L := lt_of_lt_of_le (Finset.mem_range.mp ha) hnL
    have hb' : b < L := lt_of_lt_of_le (Finset.mem_range.mp hb) hnL
    have h' := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h'
  calc g k - g i
      ≤ ∑ s ∈ Finset.range n, |g (i + (s : ZMod L) + 1) - g (i + (s : ZMod L))| := by
        rw [tel]
        refine Finset.sum_le_sum fun s _ => ?_
        have e : i + ((s + 1 : ℕ) : ZMod L) = i + (s : ZMod L) + 1 := by
          push_cast
          ring
        rw [e]
        exact le_abs_self _
    _ = ∑ j ∈ (Finset.range n).image (fun s : ℕ => i + (s : ZMod L)), |g (j + 1) - g j| := by
        rw [Finset.sum_image inj]
    _ ≤ ∑ j, |g (j + 1) - g j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

end Ann.P8

namespace Ann

open Real

theorem part8 : FluxError := by
  intro xl xu y1 hxl hxlu hy10 hy1l hprod
  have hxu0 : 0 < xu := lt_of_lt_of_le hxl hxlu
  set rr := max (y1 * xu / xl ^ 2) (1 / 2) with hrr
  have hr : y1 * xu / xl ^ 2 ≤ rr := le_max_left _ _
  have hrr0 : 0 < rr := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hrr1 : rr < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [div_lt_one (by positivity)]
    exact hprod
  set ρ := √(√rr) with hρ
  have hρ0 : 0 < ρ := sqrt_pos.mpr (sqrt_pos.mpr hrr0)
  have hρ1 : ρ < 1 := by
    have h1 : √rr < 1 := by
      rw [sqrt_lt' one_pos]
      simpa using hrr1
    rw [hρ, sqrt_lt' one_pos]
    simpa using h1
  have hρ4 : ρ ^ 4 = rr := by
    have h1 : ρ ^ 2 = √rr := sq_sqrt (sqrt_nonneg _)
    have e : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
    rw [e, h1, sq_sqrt hrr0.le]
  set C0 := (1 / (2 * xl) + xu / xl ^ 2) * xu * y1 + (xu ^ 2 + y1 * xu) with hC0
  have hC0a : 0 ≤ (1 / (2 * xl) + xu / xl ^ 2) * xu * y1 := by positivity
  have hC0b : 0 ≤ xu ^ 2 + y1 * xu := by positivity
  have hC00 : 0 ≤ C0 := add_nonneg hC0a hC0b
  set K := 2 * C0 * (1 + 1 / xl) with hK
  have hK0 : 0 ≤ K := by positivity
  set C := 10 * K ^ 2 / (rr ^ 4 * xl ^ 4) with hC
  have hC' : 0 ≤ C := by positivity
  have ev1 := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hρ0.le hρ1).eventually_le_const
    (show (0:ℝ) < 1 by norm_num)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp ev1
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 4 by norm_num) hrr1
  refine ⟨C, ρ, hC', hρ0, hρ1, max N1 (max (4 * N2) 8), ?_⟩
  intro L _ hL h4 S t hloc w hw
  have hLN1 : N1 ≤ L := le_trans (le_max_left _ _) hL
  have hLN2 : 4 * N2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL8 : 8 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨k, hk⟩ : ∃ k, L / 4 = k + 2 := ⟨L / 4 - 2, by omega⟩
  have hLk : L = 4 * (k + 2) := by omega
  have hkN : N2 ≤ k + 2 := by omega
  set D := w ^ 2 + xl ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hxlD : xl ^ 2 ≤ D := by nlinarith
  -- the base of the power for a strong bond x and a weak bond y
  have base : ∀ x y : ℝ, xl ≤ x → x ≤ xu → 0 ≤ y → y ≤ y1 →
      0 ≤ y * (x / lamP w x y) ∧ y * (x / lamP w x y) ≤ rr := by
    intro x y hx hx2 hy hy2
    have hl : 0 < lamP w x y := lt_of_lt_of_le (by positivity) (P8.le_lamP w x y)
    have hq0 : 0 ≤ x / lamP w x y := div_nonneg (le_trans hxl.le hx) hl.le
    refine ⟨mul_nonneg hy hq0, ?_⟩
    have h1 := mul_le_mul hy2 (P8.q_le (y := y) hw hxl hx hx2) hq0 hy10
    refine le_trans h1 (le_trans ?_ hr)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hxlD
  have vb : ∀ x y : ℝ, xl ≤ x → x ≤ xu → 0 ≤ y → y ≤ y1 →
      0 ≤ (y * (x / lamP w x y)) ^ (k + 2) ∧ (y * (x / lamP w x y)) ^ (k + 2) ≤ 1 / 4 := by
    intro x y hx hx2 hy hy2
    obtain ⟨h0, h1⟩ := base x y hx hx2 hy hy2
    refine ⟨pow_nonneg h0 _, le_trans (pow_le_pow_left₀ h0 h1 _) ?_⟩
    exact le_trans (pow_le_pow_of_le_one hrr0.le hrr1.le hkN) hN2.le
  have ab : ∀ x y : ℝ, xl ≤ x → x ≤ xu → 0 ≤ y → y ≤ y1 →
      0 ≤ pairA (k + 2) w x y ∧ pairA (k + 2) w x y ≤ 1 / 2 := by
    intro x y hx hx2 hy hy2
    obtain ⟨h0, h1⟩ := vb x y hx hx2 hy hy2
    rw [P8.pairA_eq (k + 2) hw]
    set v := (y * (x / lamP w x y)) ^ (k + 2)
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg v]
  have hA : ∀ j, bondA w t j = pairA (k + 2) w (t j) (t (j + 1)) := by
    intro j
    unfold bondA
    rw [hk]
  have range : ∀ j, 0 ≤ bondA w t j ∧ bondA w t j ≤ 1 / 2 := by
    intro j
    rw [hA]
    by_cases hS : S j
    · have hS1 : ¬ S (j + 1) := fun h => (hloc.alt j).mp h hS
      obtain ⟨a, b⟩ := hloc.strong j hS
      obtain ⟨c, d⟩ := hloc.weak _ hS1
      exact ab _ _ a b c d
    · have hS1 : S (j + 1) := (hloc.alt j).mpr hS
      obtain ⟨a, b⟩ := hloc.strong _ hS1
      obtain ⟨c, d⟩ := hloc.weak j hS
      rw [P8.pairA_comm]
      exact ab _ _ a b c d
  refine ⟨fun j => ⟨(range j).1, lt_of_le_of_lt (range j).2 (by norm_num)⟩, ?_⟩
  -- neighbouring differences
  set e : ZMod L → ℝ := fun c => t c * (t (c + 1) ^ 2 - t (c - 1) ^ 2) with he
  set E := ((k + 2 : ℕ) : ℝ) * rr ^ k / D ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have pa : ∀ x y x' y' B : ℝ, xl ≤ x → x ≤ xu → 0 ≤ y → y ≤ y1 → xl ≤ x' → x' ≤ xu →
      0 ≤ y' → y' ≤ y1 →
      |(y * (x / lamP w x y)) ^ (k + 2) - (y' * (x' / lamP w x' y')) ^ (k + 2)| ≤ E * (C0 * B) →
      |pairA (k + 2) w x y - pairA (k + 2) w x' y'| ≤ E * (2 * C0 * B) := by
    intro x y x' y' B hx hx2 hy hy2 hx' hx2' hy' hy2' h
    obtain ⟨u0, u1⟩ := vb x y hx hx2 hy hy2
    obtain ⟨v0, v1⟩ := vb x' y' hx' hx2' hy' hy2'
    rw [P8.pairA_eq (k + 2) hw, P8.pairA_eq (k + 2) hw]
    refine le_trans (P8.h_lip u0 (by linarith) v0 (by linarith)) ?_
    have e' : E * (2 * C0 * B) = 2 * (E * (C0 * B)) := by ring
    rw [e']
    linarith
  have step : ∀ j, |bondA w t (j + 1) - bondA w t j| ≤ E * K * |e (j + 1)| := by
    intro j
    have e1 : j + 1 + 1 - 1 = j + 1 := by ring
    have e2 : j + 1 - 1 = j := by ring
    have hej : |e (j + 1)| = |t (j + 1)| * |t (j + 1 + 1) ^ 2 - t j ^ 2| := by
      simp only [he]
      rw [abs_mul, e2]
    have h1xl : (0:ℝ) ≤ 1 / xl := by positivity
    have target : ∀ B : ℝ, B ≤ (1 + 1 / xl) * |e (j + 1)| → E * (2 * C0 * B) ≤ E * K * |e (j + 1)| := by
      intro B hB
      have := mul_le_mul_of_nonneg_left hB (show 0 ≤ E * (2 * C0) by positivity)
      rw [hK]
      linarith
    rw [hA, hA, P8.pairA_comm (k + 2) w (t (j + 1)) (t (j + 1 + 1))]
    by_cases hS : S (j + 1)
    · have hSj : ¬ S j := fun h => (hloc.alt j).mp hS h
      have hS2 : ¬ S (j + 1 + 1) := fun h => (hloc.alt (j + 1)).mp h hS
      obtain ⟨a, b⟩ := hloc.strong _ hS
      obtain ⟨c, d⟩ := hloc.weak j hSj
      obtain ⟨c', d'⟩ := hloc.weak _ hS2
      rw [P8.pairA_comm (k + 2) w (t j) (t (j + 1))]
      set x := t (j + 1) with hx
      set y := t j with hy
      set y' := t (j + 1 + 1) with hy'
      rw [P8.pairA_comm (k + 2) w y' x]
      set B := |y' ^ 2 - y ^ 2| with hB
      have hBe : B ≤ (1 + 1 / xl) * |e (j + 1)| := by
        have hx0 : 0 ≤ x := le_trans hxl.le a
        have h1 : xl * B ≤ |e (j + 1)| := by
          rw [hej, abs_of_nonneg hx0]
          exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
        have h2 : B ≤ 1 / xl * |e (j + 1)| := by
          rw [one_div_mul_eq_div, le_div_iff₀ hxl, mul_comm]
          exact h1
        linarith [abs_nonneg (e (j + 1))]
      refine le_trans (pa x y' x y B a b c' d' a b c d ?_) (target B hBe)
      refine le_trans (P8.weak_change k hw hxl a b c' d' c d hrr0.le hrr1.le hr) ?_
      rw [← hB, ← hD]
      have h1 : (xu ^ 2 + y1 * xu) * B ≤ C0 * B :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hE0)
      rw [hE]
      ring
    · have hSj : S j := not_not.mp fun h => hS ((hloc.alt j).mpr h)
      have hS2 : S (j + 1 + 1) := (hloc.alt (j + 1)).mpr hS
      obtain ⟨a, b⟩ := hloc.strong j hSj
      obtain ⟨a', b'⟩ := hloc.strong _ hS2
      obtain ⟨c, d⟩ := hloc.weak _ hS
      set y := t (j + 1) with hy
      set x := t j with hx
      set x' := t (j + 1 + 1) with hx'
      set B := y * |x' ^ 2 - x ^ 2| with hB
      have hB0 : 0 ≤ B := mul_nonneg c (abs_nonneg _)
      have hBe : B ≤ (1 + 1 / xl) * |e (j + 1)| := by
        have h1 : B = |e (j + 1)| := by rw [hej, abs_of_nonneg c]
        have := mul_nonneg h1xl (abs_nonneg (e (j + 1)))
        linarith
      refine le_trans (pa x' y x y B a' b' c d a b c d ?_) (target B hBe)
      refine le_trans (P8.strong_change k hw hxl a' b' a b c d hrr0.le hr) ?_
      rw [← hB, ← hD]
      have h1 : ((1 / (2 * xl) + xu / xl ^ 2) * xu * y1) * B ≤ C0 * B :=
        mul_le_mul_of_nonneg_right (by linarith) hB0
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hE0)
      rw [hE]
      ring
  set Δ := E * K * ∑ j, |e j| with hΔ
  have hshift : (∑ j, |e (j + 1)|) = ∑ j, |e j| :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun j => |e j|)
  have osc : ∀ i i', bondA w t i' - bondA w t i ≤ Δ := by
    intro i i'
    refine le_trans (P8.osc_le (bondA w t) i i') ?_
    rw [hΔ, ← hshift, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => step j
  have main := P8.log_lemma (bondA w t) (fun i => (range i).1) (fun i => (range i).2) Δ osc
  rw [ZMod.card] at main
  refine le_trans main ?_
  have hQ : (∑ j, |e j|) ^ 2 ≤ (L : ℝ) * Qsum t := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod L)))
      (f := fun j => |e j|)
    rw [Finset.card_univ, ZMod.card] at h
    refine le_trans h (le_of_eq ?_)
    unfold Qsum
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq_abs]
    simp only [he]
    ring
  have hQ0 : 0 ≤ Qsum t := by
    unfold Qsum
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLρ : (L : ℝ) ^ 3 * ρ ^ L ≤ 1 := hN1 L hLN1
  have hρL : ρ ^ L = rr ^ (k + 2) := by
    rw [hLk, pow_mul, hρ4]
  have hmL : ((k + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show k + 2 ≤ L by omega)
  have hpow : ((k + 2 : ℕ) : ℝ) ^ 2 * (rr ^ k) ^ 2 * (L : ℝ) ≤ ρ ^ L / rr ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have e1 : (rr ^ k) ^ 2 * rr ^ 4 = ρ ^ L * ρ ^ L := by
      rw [hρL, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    have e2 : ((k + 2 : ℕ) : ℝ) ^ 2 * (rr ^ k) ^ 2 * (L : ℝ) * rr ^ 4
        = ((k + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) * ρ ^ L * ρ ^ L := by
      linear_combination ((k + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) * e1
    rw [e2]
    have h1 : ((k + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) ≤ (L : ℝ) ^ 3 := by
      rw [pow_succ (L : ℝ) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hmL 2)
        (Nat.cast_nonneg _)
    have h2 : ((k + 2 : ℕ) : ℝ) ^ 2 * (L : ℝ) * ρ ^ L ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0.le _)) hLρ
    have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0.le L)
    linarith
  have hDD : 1 / D ^ 4 ≤ 1 / (xl ^ 4 * D ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : xl ^ 4 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg xl) hxlD 2
      have e' : (xl ^ 2) ^ 2 = xl ^ 4 := by ring
      linarith
    have e' : D ^ 4 = D ^ 2 * D ^ 2 := by ring
    rw [e']
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  calc 10 * Δ ^ 2
      = 10 * K ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2 * (rr ^ k) ^ 2) * (1 / D ^ 4)
          * (∑ j, |e j|) ^ 2 := by
        rw [hΔ, hE]
        ring
    _ ≤ 10 * K ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2 * (rr ^ k) ^ 2) * (1 / D ^ 4)
          * ((L : ℝ) * Qsum t) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = 10 * K ^ 2 * (((k + 2 : ℕ) : ℝ) ^ 2 * (rr ^ k) ^ 2 * (L : ℝ)) * (1 / D ^ 4)
          * Qsum t := by ring
    _ ≤ 10 * K ^ 2 * (ρ ^ L / rr ^ 4) * (1 / (xl ^ 4 * D ^ 2)) * Qsum t := by
        refine mul_le_mul_of_nonneg_right ?_ hQ0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hDD (by positivity)
          (by positivity)
    _ = C * ρ ^ L * Qsum t / D ^ 2 := by
        rw [hC]
        ring

end Ann

end

section

open MeasureTheory Filter Matrix

namespace Ann

/-! ### Assembly -/

theorem parity_succ {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h2 : 2 ∣ L) (k : ZMod L) :
    (k + 1).val % 2 = 0 ↔ ¬ k.val % 2 = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ h2]
  omega

theorem sum_pairRing {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h2 : 2 ∣ L) (g : ℝ → ℝ) (x y : ℝ) :
    ∑ k, g (pairRing L x y k) = (L : ℝ) / 2 * (g x + g y) := by
  have hshift : ∑ k, g (pairRing L x y (k + 1)) = ∑ k, g (pairRing L x y k) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun k => g (pairRing L x y k)
  have hpt : ∀ k : ZMod L, g (pairRing L x y k) + g (pairRing L x y (k + 1)) = g x + g y := by
    intro k
    have h := parity_succ hL h2 k
    by_cases hk : k.val % 2 = 0
    · have h1 : ¬ (k + 1).val % 2 = 0 := fun c => h.1 c hk
      unfold pairRing
      rw [if_pos hk, if_neg h1]
    · have h1 : (k + 1).val % 2 = 0 := h.2 hk
      unfold pairRing
      rw [if_neg hk, if_pos h1, add_comm]
  have htot := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at htot
  linarith

theorem lamP_mul_lamM (w x y : ℝ) : lamP w x y * lamM w x y = (x * y) ^ 2 := by
  have h0 : 0 ≤ (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by
    have : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2
        = (w ^ 2 + (x - y) ^ 2) * (w ^ 2 + (x + y) ^ 2) := by ring
    rw [this]; positivity
  have hs := Real.sq_sqrt h0
  unfold lamM lamP
  linear_combination (-(1 : ℝ) / 4) * hs

theorem integrable_weight {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ => 1 / (w ^ 2 + c) ^ 2) (Set.Ioi 0) := by
  have hm : 0 < min 1 c := lt_min one_pos hc
  refine Integrable.integrableOn ?_
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (1 / (min 1 c) ^ 2)) ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : min 1 c * (1 + w ^ 2) ≤ w ^ 2 + c := by
      nlinarith [min_le_left (1 : ℝ) c, min_le_right (1 : ℝ) c, sq_nonneg w]
    have h2 : (min 1 c) ^ 2 * (1 + w ^ 2) ≤ (w ^ 2 + c) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg w, mul_nonneg (sq_nonneg (min 1 c)) (sq_nonneg w),
        mul_nonneg (mul_nonneg (sq_nonneg (min 1 c)) (sq_nonneg w)) (sq_nonneg w)]
    have h3 := one_div_le_one_div_of_le (by positivity) h2
    refine h3.trans (le_of_eq ?_)
    field_simp

set_option maxHeartbeats 1000000 in
theorem assembly (h1 : DetFormula) (h2 : SpectralFormula) (h3 : BulkFormula) (h4 : PairFormula)
    (h5 : Chessboard) (h6 : Localisation) (h7 : Gain) (h8 : FluxError) : Conjecture := by
  intro f hf x0 y0 hmem hmin huniq hlt
  have H : Hyp f x0 y0 := ⟨hf, hmem, hmin, huniq, hlt⟩
  have hy0 : 0 ≤ y0 := hmem.1
  obtain ⟨ε, hε, hε8, hεy⟩ : ∃ ε > (0 : ℝ), ε ≤ (x0 - y0) / 8 ∧ (0 < y0 → ε < y0) := by
    by_cases h : 0 < y0
    · refine ⟨min ((x0 - y0) / 8) (y0 / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
        fun _ => lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · exact ⟨(x0 - y0) / 8, by linarith, le_refl _, fun c => absurd c h⟩
  obtain ⟨xl, hxl⟩ : ∃ a, a = x0 - ε := ⟨_, rfl⟩
  obtain ⟨xu, hxu⟩ : ∃ a, a = x0 + ε := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ a, a = y0 + ε := ⟨_, rfl⟩
  have hxl0 : 0 < xl := by linarith
  have hxlu : xl ≤ xu := by linarith
  have hy10 : 0 ≤ y1 := by linarith
  have hy1l : y1 < xl := by linarith
  have hprod : y1 * xu < xl ^ 2 := by
    have hk : ε * (3 * x0 + y0) < x0 * (x0 - y0) := by
      have a : ε * (3 * x0 + y0) ≤ (x0 - y0) / 8 * (4 * x0) :=
        mul_le_mul hε8 (by linarith) (by linarith) (by linarith)
      nlinarith [mul_pos (show 0 < x0 by linarith) (show 0 < x0 - y0 by linarith)]
    rw [hy1, hxu, hxl]; nlinarith
  obtain ⟨Lc, hLc⟩ := h6 f x0 y0 H ε hε
  obtain ⟨L1, hL1⟩ := h7 xl xu hxl0 hxlu
  obtain ⟨C, ρ, hC, hρ0, hρ1, L2, hL2⟩ := h8 xl xu y1 hxl0 hxlu hy10 hy1l hprod
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ w in Set.Ioi (0 : ℝ), 1 / (w ^ 2 + xl ^ 2) ^ 2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ setIntegral_nonneg measurableSet_Ioi fun w _ => by positivity
  have htend : Tendsto (fun n : ℕ => 18432 * 64 * (C * I) * ((n : ℝ) ^ 13 * ρ ^ n)) atTop (nhds 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_lt_one 13 hρ0.le hρ1).const_mul (18432 * 64 * (C * I))
    simpa using this
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 (htend.eventually_lt_const one_pos)
  refine ⟨max Lc (max L1 (max L2 (max L3 (max ⌈xu⌉₊ 4)))), ?_⟩
  intro L _ hL h4L t ht
  have hLc' : Lc ≤ L := le_trans (le_max_left _ _) hL
  replace hL := le_trans (le_max_right _ _) hL
  have hL1' : L1 ≤ L := le_trans (le_max_left _ _) hL
  replace hL := le_trans (le_max_right _ _) hL
  have hL2' : L2 ≤ L := le_trans (le_max_left _ _) hL
  replace hL := le_trans (le_max_right _ _) hL
  have hL3' : L3 ≤ L := le_trans (le_max_left _ _) hL
  replace hL := le_trans (le_max_right _ _) hL
  have hLxu : ⌈xu⌉₊ ≤ L := le_trans (le_max_left _ _) hL
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hL
  have h2L : 2 ∣ L := dvd_trans (by norm_num) h4L
  obtain ⟨m, hm⟩ := h4L
  have hm1 : 1 ≤ m := by omega
  have h4L : 4 ∣ L := ⟨m, hm⟩
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨S, halt, hstr, hweak⟩ := hLc L hLc' h4L t ht
  have hloc : Localised xl xu y1 S t := by
    refine ⟨halt, fun j hj => ?_, fun j hj => ?_⟩
    · have := abs_le.1 (hstr j hj)
      constructor <;> linarith [this.1, this.2]
    · have := abs_le.1 (hweak j hj)
      exact ⟨ht.1 j, by linarith [this.2]⟩
  -- the spectral formula for rings
  have hsp : ∀ u : ZMod L → ℝ, (∀ w : ℝ, 0 < w → 0 < D0 w u) ∧
      IntegrableOn (fun w => Real.log (D0 w u / w ^ L)) (Set.Ioi 0) ∧
      absSum u = 2 / Real.pi * ∫ w in Set.Ioi 0, Real.log (D0 w u / w ^ L) := by
    intro u
    have h := h2 (ZMod L) (ringMatrix u) (ringMatrix_isHermitian u) (fun w => D0 w u)
      (h1 L hL4 h4L u)
    rw [ZMod.card] at h
    exact h
  obtain ⟨P, hP⟩ : ∃ P : ZMod L → ZMod L → ℝ, P = fun j => pairRing L (t j) (t (j + 1)) :=
    ⟨_, rfl⟩
  have hPnn : ∀ j k, 0 ≤ P j k := by
    intro j k
    rw [hP]; simp only [pairRing]
    split_ifs
    · exact ht.1 _
    · exact ht.1 _
  have hge : ∀ j, energy f t ≤ energy f (P j) := fun j => ht.2 _ (hPnn j)
  obtain ⟨F, hF⟩ : ∃ F : (ZMod L → ℝ) → ℝ → ℝ, F = fun u w => Real.log (D0 w u / w ^ L) :=
    ⟨_, rfl⟩
  have hFint : ∀ u, IntegrableOn (F u) (Set.Ioi 0) := fun u => by rw [hF]; exact (hsp u).2.1
  have hE : ∀ u : ZMod L → ℝ,
      energy f u = -(2 / Real.pi * ∫ w in Set.Ioi 0, F u w) + ∑ j, f (u j) := by
    intro u; unfold energy; rw [(hsp u).2.2, hF]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun w => (∑ j, F (P j) w) / L - F t w := ⟨_, rfl⟩
  have hsumint : IntegrableOn (fun w => (∑ j, F (P j) w) / L) (Set.Ioi 0) :=
    (integrable_finsetSum _ fun j _ => hFint (P j)).div_const _
  have hhint : IntegrableOn h (Set.Ioi 0) := by rw [hh]; exact hsumint.sub (hFint t)
  have hhval : ∫ w in Set.Ioi 0, h w
      = (∑ j, ∫ w in Set.Ioi 0, F (P j) w) / L - ∫ w in Set.Ioi 0, F t w := by
    rw [hh, integral_sub hsumint (hFint t), integral_div,
      integral_finsetSum _ fun j _ => hFint (P j)]
  have hfsum : ∑ j, ∑ k, f (P j k) = (L : ℝ) * ∑ j, f (t j) := by
    have e : ∀ j, ∑ k, f (P j k) = (L : ℝ) / 2 * (f (t j) + f (t (j + 1))) := by
      intro j; rw [hP]; exact sum_pairRing hL4 h2L f _ _
    have hs : ∑ j, f (t (j + 1)) = ∑ j, f (t j) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun k => f (t k)
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Finset.sum_add_distrib, hs]
    ring
  have hdiff : ∑ j, (energy f (P j) - energy f t)
      = -(2 * L / Real.pi) * ∫ w in Set.Ioi 0, h w := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.sum_congr rfl fun j _ => hE (P j), hE t, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, hfsum, hhval]
    field_simp
    ring
  have hdiffnn : 0 ≤ ∑ j, (energy f (P j) - energy f t) :=
    Finset.sum_nonneg fun j _ => sub_nonneg.2 (hge j)
  have hk : 0 < 2 * (L : ℝ) / Real.pi := div_pos (by linarith) Real.pi_pos
  have hhle : ∫ w in Set.Ioi 0, h w ≤ 0 := by
    by_contra c
    have := mul_pos hk (not_le.1 c)
    linarith [hdiff ▸ hdiffnn]
  -- the pointwise lower bound
  have hQ0 : 0 ≤ Qsum t := Finset.sum_nonneg fun c _ => by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Qsum t / (18432 * L * ((L : ℝ) ^ 2 + 1) ^ 6) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ div_nonneg hQ0 (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = C * ρ ^ L * Qsum t := ⟨_, rfl⟩
  have hlow : ∀ w ∈ Set.Ioi (0 : ℝ),
      (Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2 + 1)).indicator (fun _ => A) w
        - B * (1 / (w ^ 2 + xl ^ 2) ^ 2) ≤ h w := by
    intro w hw
    have hw0 : (0 : ℝ) < w := hw
    obtain ⟨hab, herr⟩ := hL2 L hL2' h4L S t hloc w hw0
    obtain ⟨hcb, hcs⟩ := h5 L h4L w hw0 t ht.1
    have hprodnn : 0 ≤ ∏ j, t j := Finset.prod_nonneg fun j _ => ht.1 j
    have hpair := fun j => h4 L m hm w (t j) (t (j + 1))
    have hD0P : ∀ j, 0 < D0 w (P j) := fun j => (hsp (P j)).1 w hw0
    have hDpiP : ∀ j, 0 < Dpi w (P j) := by
      intro j
      have e : Dpi w (P j) = D0 w (P j) + 4 * ∏ k, P j k := by unfold Dpi D0; ring
      have : 0 ≤ ∏ k, P j k := Finset.prod_nonneg fun k _ => hPnn j k
      linarith [hD0P j]
    have hbond : ∀ j, bondA w t j ^ 2 = 4 * (t j * t (j + 1)) ^ (2 * m) / Dpi w (P j) := by
      intro j
      have hLm : L / 4 = m := by omega
      have e : Dpi w (P j)
          = (lamP w (t j) (t (j + 1)) ^ m + lamM w (t j) (t (j + 1)) ^ m) ^ 2 := by
        rw [hP]; exact (hpair j).2
      rw [e]; unfold bondA pairA; rw [hLm, div_pow, mul_pow, ← pow_mul, mul_comm m 2]; norm_num
    have hD0P' : ∀ j, D0 w (P j) = Dpi w (P j) * (1 - bondA w t j ^ 2) := by
      intro j
      have e1 : Dpi w (P j)
          = (lamP w (t j) (t (j + 1)) ^ m + lamM w (t j) (t (j + 1)) ^ m) ^ 2 := by
        rw [hP]; exact (hpair j).2
      have e2 : D0 w (P j)
          = (lamP w (t j) (t (j + 1)) ^ m - lamM w (t j) (t (j + 1)) ^ m) ^ 2 := by
        rw [hP]; exact (hpair j).1
      have e3 : (t j * t (j + 1)) ^ (2 * m)
          = lamP w (t j) (t (j + 1)) ^ m * lamM w (t j) (t (j + 1)) ^ m := by
        rw [← mul_pow, lamP_mul_lamM, pow_mul]
      rw [mul_sub, mul_one, hbond j, mul_div_cancel₀ _ (hDpiP j).ne', e3, e2, e1]
      ring
    have hb1 : ∀ j, 0 < 1 - bondA w t j ^ 2 := by
      intro j
      have := hab j
      nlinarith
    have hD0t : 0 < D0 w t := (hsp t).1 w hw0
    have hDpit : Dpi w t = D0 w t + 4 * ∏ j, t j := by unfold Dpi D0; ring
    have hDpit0 : 0 < Dpi w t := by linarith
    obtain ⟨u, hu⟩ : ∃ u, u = 4 * (∏ j, t j) / Dpi w t := ⟨_, rfl⟩
    have hD0u : D0 w t = Dpi w t * (1 - u) := by
      rw [hu, mul_sub, mul_one, mul_div_cancel₀ _ hDpit0.ne']; linarith
    have hu1 : 0 < 1 - u := by
      have h' : 0 < Dpi w t * (1 - u) := hD0u ▸ hD0t
      exact pos_of_mul_pos_right h' hDpit0.le
    obtain ⟨Pr, hPr⟩ : ∃ Pr, Pr = ∏ j, Dpi w (P j) := ⟨_, rfl⟩
    have hPr0 : 0 < Pr := hPr ▸ Finset.prod_pos fun j _ => hDpiP j
    have hlogPr : Real.log Pr = ∑ j, Real.log (Dpi w (P j)) := by
      rw [hPr, Real.log_prod fun j _ => (hDpiP j).ne']
    have hcycle : ∏ j, (t j * t (j + 1)) ^ (2 * m) = (∏ j, t j) ^ L := by
      have hs : ∏ j, t (j + 1) = ∏ j, t j :=
        Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) t
      rw [Finset.prod_pow, Finset.prod_mul_distrib, hs, ← pow_two, ← pow_mul]
      congr 1; omega
    have hG : (∏ j, bondA w t j ^ 2) ^ ((L : ℝ)⁻¹)
        = 4 * (∏ j, t j) / Pr ^ ((L : ℝ)⁻¹) := by
      have e : ∏ j, bondA w t j ^ 2 = (4 * ∏ j, t j) ^ L / Pr := by
        rw [Finset.prod_congr rfl fun j _ => hbond j, Finset.prod_div_distrib,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, hcycle,
          ← mul_pow, hPr]
      rw [e, Real.div_rpow (by positivity) hPr0.le,
        Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    have hGu : (∏ j, bondA w t j ^ 2) ^ ((L : ℝ)⁻¹) ≤ u := by
      rw [hG, hu]
      have : Dpi w t ≤ Pr ^ ((L : ℝ)⁻¹) := by
        rw [← Real.log_le_log_iff hDpit0 (Real.rpow_pos_of_pos hPr0 _), Real.log_rpow hPr0, hlogPr,
          inv_mul_eq_div]
        rw [hP]; exact hcb
      exact div_le_div_of_nonneg_left (by positivity) hDpit0 this
    have hlog1 : Real.log (D0 w t) ≤ Real.log (Dpi w t)
        + Real.log (1 - (∏ j, bondA w t j ^ 2) ^ ((L : ℝ)⁻¹)) := by
      rw [hD0u, Real.log_mul hDpit0.ne' hu1.ne']
      have := Real.log_le_log hu1 (show 1 - u ≤ 1 - (∏ j, bondA w t j ^ 2) ^ ((L : ℝ)⁻¹) by linarith)
      linarith
    have hhw : h w = (∑ j, Real.log (D0 w (P j))) / L - Real.log (D0 w t) := by
      have hwL : w ^ L ≠ 0 := pow_ne_zero _ hw0.ne'
      have e : ∀ v : ZMod L → ℝ, 0 < D0 w v → F v w = Real.log (D0 w v) - Real.log (w ^ L) := by
        intro v hv; rw [hF]; exact Real.log_div hv.ne' hwL
      rw [hh]; dsimp only
      rw [Finset.sum_congr rfl fun j _ => e (P j) (hD0P j), e t hD0t, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      ring
    have hsplit : (∑ j, Real.log (D0 w (P j))) / L
        = (∑ j, Real.log (Dpi w (P j))) / L
          - (∑ j, -Real.log (1 - bondA w t j ^ 2)) / L := by
      have e : ∀ j, Real.log (D0 w (P j))
          = Real.log (Dpi w (P j)) - -Real.log (1 - bondA w t j ^ 2) := by
        intro j
        rw [hD0P' j, Real.log_mul (hDpiP j).ne' (hb1 j).ne', sub_neg_eq_add]
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_div]
    have herr' : C * ρ ^ L * Qsum t / (w ^ 2 + xl ^ 2) ^ 2 = B * (1 / (w ^ 2 + xl ^ 2) ^ 2) := by
      rw [hB]; ring
    have hPsum : (∑ j, Real.log (Dpi w (pairRing L (t j) (t (j + 1))))) / L
        = (∑ j, Real.log (Dpi w (P j))) / L := by rw [hP]
    rw [hPsum] at hcb hcs
    have hgain : (Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2 + 1)).indicator (fun _ => A) w
        ≤ (∑ j, Real.log (Dpi w (P j))) / L - Real.log (Dpi w t) := by
      by_cases hwin : w ∈ Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2 + 1)
      · rw [Set.indicator_of_mem hwin]
        have hsq : ∀ j, t j ^ 2 ≤ xu ^ 2 := by
          intro j
          refine pow_le_pow_left₀ (ht.1 j) ?_ 2
          by_cases hj : S j
          · exact (hloc.strong j hj).2
          · linarith [(hloc.weak j hj).2]
        have hxuw : xu ^ 2 ≤ w ^ 2 := by
          refine pow_le_pow_left₀ (by linarith) ?_ 2
          have a : xu ≤ (L : ℝ) := le_trans (Nat.le_ceil xu) (by exact_mod_cast hLxu)
          have b : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          linarith [hwin.1]
        have hg := hL1 L hL1' h4L y1 S t (by linarith) hloc w hwin.1 hwin.2
        have hc := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcs (xu ^ 2) hsq hxuw c
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          ← Finset.sum_div] at hc
        have hw6 : w ^ 6 ≤ ((L : ℝ) ^ 2 + 1) ^ 6 := pow_le_pow_left₀ hw0.le hwin.2 6
        have hA' : A * (18432 * L * w ^ 6) ≤ Qsum t := by
          have e : A * (18432 * L * ((L : ℝ) ^ 2 + 1) ^ 6) = Qsum t := by
            rw [hA]; field_simp
          refine le_trans ?_ e.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw6 (by positivity)) hA0
        have hA'' : A * (72 * L) ≤ Qsum t / (256 * w ^ 6) := by
          rw [le_div_iff₀ (by positivity)]
          linear_combination hA'
        have hfin := le_trans hA'' hg
        have hmul : A * L ≤ (L : ℝ) * ((∑ j, Real.log (Dpi w (P j))) / L
            - Real.log (Dpi w t)) := by
          rw [mul_sub]
          linarith [hfin, hc]
        rw [mul_comm A] at hmul
        exact le_of_mul_le_mul_left hmul hLpos
      · rw [Set.indicator_of_notMem hwin]
        exact sub_nonneg.2 hcb
    rw [hhw, hsplit]
    linarith [herr, herr', hlog1, hgain]
  have hwinsub : Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2 + 1) ⊆ Set.Ioi 0 :=
    fun w hw => lt_of_lt_of_le (by positivity) hw.1
  have hind : IntegrableOn ((Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 2 + 1)).indicator fun _ => A)
      (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn
  have hwt := (integrable_weight (show 0 < xl ^ 2 by positivity)).const_mul B
  have hint : A - B * I ≤ ∫ w in Set.Ioi 0, h w := by
    have hm' := setIntegral_mono_on (hind.sub hwt) hhint measurableSet_Ioi hlow
    simp only [Pi.sub_apply] at hm'
    rw [integral_sub hind hwt, integral_const_mul, ← hI, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.2 hwinsub, setIntegral_const] at hm'
    simpa using hm'
  have hQz : Qsum t = 0 := by
    by_contra c
    have hQpos : 0 < Qsum t := lt_of_le_of_ne hQ0 (Ne.symm c)
    have hsmall := hL3 L hL3'
    have hD : (0 : ℝ) < 18432 * L * ((L : ℝ) ^ 2 + 1) ^ 6 := by positivity
    have hDle : 18432 * (L : ℝ) * ((L : ℝ) ^ 2 + 1) ^ 6 ≤ 18432 * 64 * (L : ℝ) ^ 13 := by
      have a : (L : ℝ) ^ 2 + 1 ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
      have b := pow_le_pow_left₀ (by positivity) a 6
      have d := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 18432 * L by positivity)
      refine d.trans (le_of_eq ?_)
      ring
    have hkey : C * ρ ^ L * I * (18432 * L * ((L : ℝ) ^ 2 + 1) ^ 6) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDle
        (mul_nonneg (mul_nonneg hC (pow_nonneg hρ0.le _)) hI0)) ?_
      refine lt_of_eq_of_lt ?_ hsmall
      ring
    have hBI : B * I < A := by
      rw [hA, lt_div_iff₀ hD, hB]
      have := mul_lt_mul_of_pos_left hkey hQpos
      linear_combination this
    linarith
  have hhzero : ∫ w in Set.Ioi 0, h w = 0 := by
    have hA00 : A = 0 := by rw [hA, hQz, zero_div]
    have hB00 : B = 0 := by rw [hB, hQz, mul_zero]
    rw [hA00, hB00] at hint
    linarith
  have heq : ∀ j, energy f (P j) = energy f t := by
    intro j
    have hz : ∑ j, (energy f (P j) - energy f t) = 0 := by rw [hdiff, hhzero, mul_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hge j)).1 hz j
      (Finset.mem_univ _)
    linarith
  have hterm : ∀ c, t c = 0 ∨ t (c + 1) = t (c - 1) := by
    intro c
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity).1 hQz c (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h0)
    · have h0' := pow_eq_zero_iff two_ne_zero |>.1 h0
      exact Or.inr ((pow_left_inj₀ (ht.1 _) (ht.1 _) two_ne_zero).1 (sub_eq_zero.1 h0'))
  -- weak bonds repeat
  have hW : ∀ j, ¬ S j → t (j + 2) = t j := by
    intro j hj
    have hc : S (j + 1) := (halt j).2 hj
    rcases hterm (j + 1) with h0 | h0
    · linarith [(hloc.strong _ hc).1]
    · rwa [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at h0
  -- energy of a dimerised ring
  have hdim : ∀ x, 0 ≤ x → energy f (pairRing L x 0) = L * bulk f x 0 := by
    intro x hx
    have hbulk := (h3 x 0 hx le_rfl).2
    have hsq : (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + (0 : ℝ) ^ 2 + 2 * x * 0 * Real.cos θ))
        = 2 * Real.pi * x := by
      simp [Real.sqrt_sq hx]
    have hlog : ∀ w ∈ Set.Ioi (0 : ℝ),
        F (pairRing L x 0) w = (2 * m : ℕ) * Real.log (lamP w x 0 / w ^ 2) := by
      intro w _
      have hl : lamP w x 0 = w ^ 2 + x ^ 2 := by
        unfold lamP
        have : (w ^ 2 + x ^ 2 + (0 : ℝ) ^ 2) ^ 2 - 4 * (x * 0) ^ 2 = (w ^ 2 + x ^ 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by positivity)]; ring
      have hlm : lamM w x 0 = 0 := by unfold lamM; rw [hl]; ring
      have e := (h4 L m hm w x 0).1
      rw [hlm, zero_pow (by omega), sub_zero] at e
      rw [hF]; dsimp only
      rw [e, ← Real.log_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm m 2,
        show 2 * (2 * m) = L by omega]
    have hI1 : ∫ w in Set.Ioi 0, F (pairRing L x 0) w = (2 * m : ℕ) * (Real.pi * x) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hlog, integral_const_mul]
      congr 1
      rw [hsq] at hbulk
      field_simp at hbulk
      linarith
    have hLm : (L : ℝ) = 4 * m := by exact_mod_cast hm
    rw [hE, hI1, sum_pairRing hL4 h2L]
    unfold bulk
    rw [hsq, hLm]
    push_cast
    field_simp
    ring
  have hxx : ∀ j, S j → t (j + 1) = 0 → t j = x0 := by
    intro j hj h0
    have hy00 : y0 = 0 := by
      by_contra c
      have hpos : 0 < y0 := lt_of_le_of_ne hy0 (Ne.symm c)
      have hw' : ¬ S (j + 1) := fun c' => (halt j).1 c' hj
      have := abs_le.1 (hweak _ hw')
      linarith [this.1, hεy hpos]
    have hx00 : 0 ≤ x0 := by linarith
    have e1 : energy f (pairRing L (t j) 0) = energy f t := by
      have := heq j
      rw [hP] at this
      simpa [h0] using this
    have e2 : energy f t ≤ energy f (pairRing L x0 0) := by
      refine ht.2 _ fun k => ?_
      unfold pairRing; split_ifs
      · exact hx00
      · exact le_rfl
    rw [← e1, hdim _ (ht.1 j), hdim _ hx00] at e2
    have e3 : bulk f (t j) 0 ≤ bulk f x0 0 := le_of_mul_le_mul_left e2 hLpos
    have hq : ((t j, (0 : ℝ)) : ℝ × ℝ) ∈ quadrant := ⟨le_rfl, ht.1 j⟩
    have hm' : IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant (t j, 0) := by
      refine isMinOn_iff.2 fun q hq' => ?_
      have := isMinOn_iff.1 hmin q hq'
      rw [hy00] at this
      exact le_trans e3 this
    exact congrArg Prod.fst (huniq _ hq hm')
  intro j
  by_cases hj : S j
  · have hw1 : ¬ S (j + 1) := fun c => (halt j).1 c hj
    rcases hterm (j + 1) with h0 | h0
    · have hj2 : S (j + 2) := by
        have := (halt (j + 1)).2 hw1
        rwa [add_assoc, one_add_one_eq_two] at this
      have h3' : t (j + 2 + 1) = 0 := by
        have e := hW (j + 1) hw1
        rw [show j + 2 + 1 = j + 1 + 2 by ring, e, h0]
      rw [hxx _ hj2 h3', hxx _ hj h0]
    · rwa [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at h0
  · exact hW j hj

theorem main : Conjecture :=
  assembly part1 part2 part3 part4 part5 (part6 part1 part2 part3 part4 part5) part7 part8

/-- The form of the problem statement (as in Statement.lean), from `Conjecture`. -/
theorem public_form (hC : Conjecture) (f : ℝ → ℝ) (hf : Admissible f)
    (huniq : ∃! p : ℝ × ℝ, p ∈ quadrant ∧ IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant p)
    (hlt : ∀ p ∈ quadrant, IsMinOn (fun p : ℝ × ℝ => bulk f p.1 p.2) quadrant p → p.2 < p.1) :
    ∃ Lc : ℕ, ∀ (L : ℕ) [NeZero L], Lc ≤ L → 4 ∣ L → ∀ t : ZMod L → ℝ, (∀ j, 0 ≤ t j) →
      (∀ t' : ZMod L → ℝ, (∀ j, 0 ≤ t' j) → energy f t ≤ energy f t') → ∀ j, t (j + 2) = t j := by
  obtain ⟨p, ⟨hm, hmin⟩, hu⟩ := huniq
  obtain ⟨Lc, h⟩ := hC f hf p.1 p.2 hm hmin (fun q hq hq' => hu q ⟨hq, hq'⟩) (hlt p hm hmin)
  exact ⟨Lc, fun L _ hL h4 t h0 htm => h L hL h4 t ⟨h0, htm⟩⟩

end Ann

end

/-! ### Translation to the statement: `Fin L` for `ZMod L`, roots of the characteristic polynomial for eigenvalues -/

section

open MeasureTheory Filter Matrix

namespace Ann.Br

/-- The next site, on `ZMod`. -/
def nx {n : ℕ} (i : ZMod (n + 1)) : ZMod (n + 1) := OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next (L := n + 1) i

theorem nx_eq {n : ℕ} (i : ZMod (n + 1)) : nx i = i + 1 := by
  have h : ∀ i : Fin (n + 1), OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next i = i + 1 := by
    intro i
    apply Fin.ext
    simp [OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next, Fin.val_add]
  exact h i

theorem nx_nx {n : ℕ} (i : ZMod (n + 1)) : nx (nx i) = i + 2 := by
  rw [nx_eq, nx_eq, add_assoc, one_add_one_eq_two]

open OMA.S_huckel_large_4k_annulenes_bond_alternation_stable in
theorem huckel_eq {n : ℕ} (hn : 3 ≤ n) (t : ZMod (n + 1) → ℝ) :
    @Eq (Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℝ) (huckel (L := n + 1) t) (ringMatrix t) := by
  refine @Matrix.ext (ZMod (n + 1)) (ZMod (n + 1)) ℝ _ _ fun i j => ?_
  change (if j = nx i then t i else
    if i = nx j then t j else 0) =
    (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)
  rw [nx_eq, nx_eq]
  by_cases h1 : j = i + 1
  · have h2 : ¬ i = j + 1 := by
      intro h
      rw [h1] at h
      have h3 : ((2 : ℕ) : ZMod (n + 1)) = 0 := by
        push_cast
        linear_combination -h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 (n + 1)).1 h3)
      omega
    rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
  · rw [if_neg h1, if_neg h1, zero_add]

theorem roots_sum {L : ℕ} [NeZero L] (t : ZMod L → ℝ) :
    ((ringMatrix t).charpoly.roots.map fun x => |x|).sum = absSum t := by
  rw [(ringMatrix_isHermitian t).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem energy_eq {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) (t : ZMod (n + 1) → ℝ) :
    OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.energy (L := n + 1) f t = energy f t := by
  have h := roots_sum t
  rw [← huckel_eq hn t] at h
  unfold energy
  rw [← h]
  rfl

theorem transfer (hC : Conjecture) :
    type_of% @OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.main := by
  rintro f ⟨hc, C, T, hC4, hT⟩ ⟨x0, y0, h0, hlt, hmin, hu⟩
  obtain ⟨Lc, h⟩ := hC f ⟨hc, C, hC4, eventually_atTop.2 ⟨T, hT⟩⟩ x0 y0 ⟨h0, hlt.le⟩
    (isMinOn_iff.2 fun q hq => hmin q.1 q.2 hq.1 hq.2)
    (fun p hp hm => by
      have := hu p.1 p.2 hp.1 hp.2 (isMinOn_iff.1 hm (x0, y0) ⟨h0, hlt.le⟩)
      exact Prod.ext this.1 this.2) hlt
  refine ⟨Lc, fun L hL h4 hd t ht hm j => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hn : 3 ≤ n := by omega
  let u : ZMod (n + 1) → ℝ := t
  let k : ZMod (n + 1) := j
  have key : u (k + 2) = u k :=
    h (n + 1) hL (Nat.dvd_of_mod_eq_zero hd) u ⟨ht, fun s hs =>
      (energy_eq hn f u).symm.le.trans ((hm s hs).trans (energy_eq hn f s).le)⟩ k
  have e : u (nx (nx k)) = u (k + 2) := congrArg u (nx_nx k)
  exact e.trans key

end Ann.Br

end
theorem OMA.solution : type_of% @OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.main :=
  Ann.Br.transfer Ann.main
