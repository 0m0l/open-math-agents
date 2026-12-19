import OMAStatements.S_mo_480555
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
open OMA.S_mo_480555

namespace OMA.Mo480555

/-! ## Part 1: Explicit 12-dimensional counterexample `c0` over `ℤ[√10]` -/

/-- Exact elements of `ℤ[√10]` represented as pairs `re + im * √10`. -/
structure ZSqrt10 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def zzero : ZSqrt10 := ⟨0, 0⟩
def zadd (x y : ZSqrt10) : ZSqrt10 := ⟨x.re + y.re, x.im + y.im⟩
def zneg (x : ZSqrt10) : ZSqrt10 := ⟨-x.re, -x.im⟩
def zmul (x y : ZSqrt10) : ZSqrt10 :=
  ⟨x.re * y.re + 10 * x.im * y.im, x.re * y.im + x.im * y.re⟩

def zsum12 (f : Fin 12 → ZSqrt10) : ZSqrt10 :=
  zadd (f 0) (zadd (f 1) (zadd (f 2) (zadd (f 3) (zadd (f 4) (zadd (f 5)
    (zadd (f 6) (zadd (f 7) (zadd (f 8) (zadd (f 9) (zadd (f 10) (f 11)))))))))))

noncomputable def toReal (x : ZSqrt10) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 10

private lemma toReal_zero : toReal zzero = 0 := by
  simp [toReal, zzero]

private lemma toReal_add (x y : ZSqrt10) : toReal (zadd x y) = toReal x + toReal y := by
  simp only [toReal, zadd, Int.cast_add]
  ring

private lemma toReal_neg (x : ZSqrt10) : toReal (zneg x) = -toReal x := by
  simp only [toReal, zneg, Int.cast_neg]
  ring

private lemma toReal_mul (x y : ZSqrt10) : toReal (zmul x y) = toReal x * toReal y := by
  simp only [toReal, zmul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hs : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  calc
    (x.re : ℝ) * (y.re : ℝ) + 10 * (x.im : ℝ) * (y.im : ℝ) +
        ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * Real.sqrt 10
      = (x.re : ℝ) * (y.re : ℝ) + (Real.sqrt 10 * Real.sqrt 10) * (x.im : ℝ) * (y.im : ℝ) +
        ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * Real.sqrt 10 := by rw [hs]
    _ = ((x.re : ℝ) + (x.im : ℝ) * Real.sqrt 10) * ((y.re : ℝ) + (y.im : ℝ) * Real.sqrt 10) := by
        ring

private lemma toReal_sum12 (f : Fin 12 → ZSqrt10) :
    toReal (zsum12 f) = ∑ l : Fin 12, toReal (f l) := by
  simp only [zsum12, toReal_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Upper-triangular nonzero structure constants (`i < j`) of the `d = 12` filiform
    algebra over `ℤ[√10]`. -/
def T0_upper (i j k : ℕ) : ZSqrt10 :=
  match i, j, k with
  | 0, 1, 2 => ⟨1, 0⟩
  | 0, 2, 3 => ⟨1, 0⟩
  | 0, 3, 4 => ⟨1, 0⟩
  | 0, 4, 5 => ⟨1, 0⟩
  | 0, 5, 6 => ⟨1, 0⟩
  | 0, 6, 7 => ⟨1, 0⟩
  | 0, 7, 8 => ⟨1, 0⟩
  | 0, 8, 9 => ⟨1, 0⟩
  | 0, 9, 10 => ⟨1, 0⟩
  | 0, 10, 11 => ⟨1, 0⟩
  | 1, 2, 3 => ⟨-1, 0⟩
  | 1, 2, 4 => ⟨-30, 9⟩
  | 1, 2, 5 => ⟨-2220, 708⟩
  | 1, 2, 6 => ⟨-67310, 21328⟩
  | 1, 2, 8 => ⟨3246480, -1025460⟩
  | 1, 3, 4 => ⟨-1, 0⟩
  | 1, 3, 5 => ⟨-30, 9⟩
  | 1, 3, 6 => ⟨-2220, 708⟩
  | 1, 3, 7 => ⟨-67310, 21328⟩
  | 1, 3, 9 => ⟨3246480, -1025460⟩
  | 1, 4, 5 => ⟨-1, 0⟩
  | 1, 4, 6 => ⟨-12, 3⟩
  | 1, 4, 7 => ⟨-1220, 394⟩
  | 1, 4, 8 => ⟨-66890, 21232⟩
  | 1, 4, 10 => ⟨3246480, -1025460⟩
  | 1, 5, 6 => ⟨-1, 0⟩
  | 1, 5, 7 => ⟨6, -3⟩
  | 1, 5, 8 => ⟨-220, 80⟩
  | 1, 5, 9 => ⟨-66470, 21136⟩
  | 1, 5, 11 => ⟨3246480, -1025460⟩
  | 1, 6, 7 => ⟨-1, 0⟩
  | 1, 6, 8 => ⟨10, -5⟩
  | 1, 6, 9 => ⟨780, -234⟩
  | 1, 6, 10 => ⟨-66050, 21040⟩
  | 1, 7, 8 => ⟨-1, 0⟩
  | 1, 7, 9 => ⟨0, -3⟩
  | 1, 7, 10 => ⟨1780, -548⟩
  | 1, 7, 11 => ⟨-65630, 20944⟩
  | 1, 8, 9 => ⟨-1, 0⟩
  | 1, 8, 10 => ⟨-30, 3⟩
  | 1, 8, 11 => ⟨2780, -862⟩
  | 1, 9, 10 => ⟨-1, 0⟩
  | 1, 9, 11 => ⟨-86, 13⟩
  | 2, 3, 6 => ⟨-18, 6⟩
  | 2, 3, 7 => ⟨-1000, 314⟩
  | 2, 3, 8 => ⟨-420, 96⟩
  | 2, 4, 7 => ⟨-18, 6⟩
  | 2, 4, 8 => ⟨-1000, 314⟩
  | 2, 4, 9 => ⟨-420, 96⟩
  | 2, 5, 8 => ⟨-4, 2⟩
  | 2, 5, 9 => ⟨-1000, 314⟩
  | 2, 5, 10 => ⟨-420, 96⟩
  | 2, 6, 9 => ⟨10, -2⟩
  | 2, 6, 10 => ⟨-1000, 314⟩
  | 2, 6, 11 => ⟨-420, 96⟩
  | 2, 7, 10 => ⟨30, -6⟩
  | 2, 7, 11 => ⟨-1000, 314⟩
  | 2, 8, 11 => ⟨56, -10⟩
  | 2, 9, 11 => ⟨-1, 0⟩
  | 3, 4, 8 => ⟨-14, 4⟩
  | 3, 5, 9 => ⟨-14, 4⟩
  | 3, 6, 10 => ⟨-20, 4⟩
  | 3, 7, 11 => ⟨-26, 4⟩
  | 3, 8, 11 => ⟨1, 0⟩
  | 4, 5, 10 => ⟨6, 0⟩
  | 4, 6, 11 => ⟨6, 0⟩
  | 4, 7, 11 => ⟨-1, 0⟩
  | 5, 6, 11 => ⟨1, 0⟩
  | _, _, _ => zzero

def T0 (i j k : Fin 12) : ZSqrt10 :=
  if i.val < j.val then T0_upper i.val j.val k.val
  else if j.val < i.val then zneg (T0_upper j.val i.val k.val)
  else zzero

noncomputable def c0 : Tensor ℝ 12 := fun i j k => toReal (T0 i j k)

private lemma T0_diag (i k : Fin 12) : T0 i i k = zzero := by
  simp [T0]

private lemma T0_skew (i j k : Fin 12) : T0 j i k = zneg (T0 i j k) := by
  by_cases h1 : i.val < j.val
  · have h2 : ¬ j.val < i.val := by omega
    simp [T0, h1, h2]
  · by_cases h2 : j.val < i.val
    · simp only [T0, h1, h2, ↓reduceIte, zneg, neg_neg]
    · simp [T0, h1, h2, zzero, zneg]

private lemma c0_diag (i k : Fin 12) : c0 i i k = 0 := by
  simp [c0, T0_diag, toReal_zero]

private lemma c0_skew (i j k : Fin 12) : c0 j i k = -c0 i j k := by
  change toReal (T0 j i k) = -toReal (T0 i j k)
  rw [T0_skew, toReal_neg]

private lemma T0_strict :
    ∀ i j k : Fin 12, T0 i j k ≠ zzero → i.val < k.val ∧ j.val < k.val := by
  decide

private lemma c0_eq_zero_of_ge (i j k : Fin 12) (h : k.val ≤ i.val ∨ k.val ≤ j.val) :
    c0 i j k = 0 := by
  by_cases hz : T0 i j k = zzero
  · simp [c0, hz, toReal_zero]
  · have hs := T0_strict i j k hz
    omega

def jac0 (a b c m : Fin 12) : ZSqrt10 :=
  zsum12 (fun l =>
    zadd (zmul (T0 b c l) (T0 a l m))
      (zadd (zmul (T0 c a l) (T0 b l m)) (zmul (T0 a b l) (T0 c l m))))

private lemma jac0_ordered :
    ∀ a b c m : Fin 12, a.val < b.val → b.val < c.val → c.val < m.val →
      jac0 a b c m = zzero := by
  decide

private noncomputable def jacR (c : Tensor ℝ 12) (a b d m : Fin 12) : ℝ :=
  ∑ l : Fin 12, (c b d l * c a l m + c d a l * c b l m + c a b l * c d l m)

private lemma jacR_c0_eq (a b d m : Fin 12) :
    jacR c0 a b d m = toReal (jac0 a b d m) := by
  simp only [jacR, jac0, c0, toReal_sum12, toReal_add, toReal_mul]
  congr 1; ext l; ring

private lemma jacR_c0_swap12 (a b d m : Fin 12) : jacR c0 b a d m = -jacR c0 a b d m := by
  simp only [jacR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [c0_skew a d l, c0_skew a b l, c0_skew b d l]
  ring

private lemma jacR_c0_swap23 (a b d m : Fin 12) : jacR c0 a d b m = -jacR c0 a b d m := by
  simp only [jacR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [c0_skew b d l, c0_skew d a l, c0_skew a b l]
  ring

private lemma jacR_c0_self12 (a d m : Fin 12) : jacR c0 a a d m = 0 := by
  have h := jacR_c0_swap12 a a d m
  linarith

private lemma jacR_c0_self23 (a b m : Fin 12) : jacR c0 a b b m = 0 := by
  have h := jacR_c0_swap23 a b b m
  linarith

private lemma jacR_c0_self13 (a b m : Fin 12) : jacR c0 a b a m = 0 := by
  rw [jacR_c0_swap12, jacR_c0_self23, neg_zero]

private lemma jacR_c0_zero_of_le (a b d m : Fin 12) (h : m.val ≤ d.val) :
    jacR c0 a b d m = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  have h1 : c0 b d l * c0 a l m = 0 := by
    by_cases hl : l.val ≤ d.val
    · rw [c0_eq_zero_of_ge b d l (Or.inr hl), zero_mul]
    · rw [c0_eq_zero_of_ge a l m (Or.inr (by omega)), mul_zero]
  have h2 : c0 d a l * c0 b l m = 0 := by
    by_cases hl : l.val ≤ d.val
    · rw [c0_eq_zero_of_ge d a l (Or.inl hl), zero_mul]
    · rw [c0_eq_zero_of_ge b l m (Or.inr (by omega)), mul_zero]
  have h3 : c0 a b l * c0 d l m = 0 := by
    rw [c0_eq_zero_of_ge d l m (Or.inl h), mul_zero]
  linarith

private lemma jacR_c0_ordered (a b d m : Fin 12) (h1 : a.val < b.val) (h2 : b.val < d.val) :
    jacR c0 a b d m = 0 := by
  by_cases hm : d.val < m.val
  · rw [jacR_c0_eq, jac0_ordered a b d m h1 h2 hm, toReal_zero]
  · exact jacR_c0_zero_of_le a b d m (by omega)

private lemma jacR_c0_all (a b d m : Fin 12) : jacR c0 a b d m = 0 := by
  by_cases hab : a = b
  · subst hab; exact jacR_c0_self12 a d m
  by_cases hbd : b = d
  · subst hbd; exact jacR_c0_self23 a b m
  by_cases had : a = d
  · subst had; exact jacR_c0_self13 a b m
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
  rcases lt_or_gt_of_ne hab' with h1 | h1
  · rcases lt_or_gt_of_ne hbd' with h2 | h2
    · exact jacR_c0_ordered a b d m h1 h2
    · rcases lt_or_gt_of_ne had' with h3 | h3
      · rw [← neg_neg (jacR c0 a b d m), ← jacR_c0_swap23, jacR_c0_ordered a d b m h3 h2, neg_zero]
      · rw [← neg_neg (jacR c0 a b d m), ← jacR_c0_swap23, jacR_c0_swap12, neg_neg,
          jacR_c0_ordered d a b m h3 h1]
  · rcases lt_or_gt_of_ne had' with h2 | h2
    · rw [← neg_neg (jacR c0 a b d m), ← jacR_c0_swap12, jacR_c0_ordered b a d m h1 h2, neg_zero]
    · rcases lt_or_gt_of_ne hbd' with h3 | h3
      · rw [← neg_neg (jacR c0 a b d m), ← jacR_c0_swap12, jacR_c0_swap23, neg_neg,
          jacR_c0_ordered b d a m h3 h2]
      · rw [← neg_neg (jacR c0 a b d m), ← jacR_c0_swap12, jacR_c0_swap23, neg_neg,
          ← neg_neg (jacR c0 b d a m), ← jacR_c0_swap12, jacR_c0_ordered d b a m h3 h1, neg_zero]

private lemma bracket_c0_self (x : Vector 12) : bracket c0 x x = 0 := by
  funext k
  simp only [bracket, Pi.zero_apply]
  have hsum : (∑ i : Fin 12, ∑ j : Fin 12, x i * x j * c0 i j k) =
      -(∑ i : Fin 12, ∑ j : Fin 12, x i * x j * c0 i j k) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [c0_skew a b k]
    ring
  linarith

private lemma bracket_c0_jacobi (x y z : Vector 12) :
    bracket c0 x (bracket c0 y z) + bracket c0 y (bracket c0 z x) +
      bracket c0 z (bracket c0 x y) = 0 := by
  funext m
  simp only [Pi.add_apply, Pi.zero_apply, bracket]
  have h1 : ∀ a b d : Vector 12,
      (∑ i : Fin 12, ∑ l : Fin 12, a i * (∑ j : Fin 12, ∑ k : Fin 12, b j * d k * c0 j k l) *
          c0 i l m) =
      ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
        a i * b j * d k * (∑ l : Fin 12, c0 j k l * c0 i l m) := by
    intro a b d
    trans (∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12, ∑ l : Fin 12,
        a i * b j * d k * (c0 j k l * c0 i l m))
    · refine Finset.sum_congr rfl fun i _ => ?_
      calc
        ∑ l : Fin 12, a i * (∑ j : Fin 12, ∑ k : Fin 12, b j * d k * c0 j k l) * c0 i l m
          = ∑ l : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
              a i * b j * d k * (c0 j k l * c0 i l m) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ j : Fin 12, ∑ l : Fin 12, ∑ k : Fin 12,
              a i * b j * d k * (c0 j k l * c0 i l m) := Finset.sum_comm
        _ = ∑ j : Fin 12, ∑ k : Fin 12, ∑ l : Fin 12,
              a i * b j * d k * (c0 j k l * c0 i l m) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [h1 x y z, h1 y z x, h1 z x y]
  -- Reindex the second and third triple sums to (i, j, k) corresponding to x i * y j * z k
  have h2 : (∑ j : Fin 12, ∑ k : Fin 12, ∑ i : Fin 12,
      y j * z k * x i * (∑ l : Fin 12, c0 k i l * c0 j l m)) =
      ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
        x i * y j * z k * (∑ l : Fin 12, c0 k i l * c0 j l m) := by
    calc
      ∑ j : Fin 12, ∑ k : Fin 12, ∑ i : Fin 12,
          y j * z k * x i * (∑ l : Fin 12, c0 k i l * c0 j l m)
        = ∑ j : Fin 12, ∑ i : Fin 12, ∑ k : Fin 12,
            y j * z k * x i * (∑ l : Fin 12, c0 k i l * c0 j l m) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
            y j * z k * x i * (∑ l : Fin 12, c0 k i l * c0 j l m) := Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
            x i * y j * z k * (∑ l : Fin 12, c0 k i l * c0 j l m) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
  have h3 : (∑ k : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12,
      z k * x i * y j * (∑ l : Fin 12, c0 i j l * c0 k l m)) =
      ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
        x i * y j * z k * (∑ l : Fin 12, c0 i j l * c0 k l m) := by
    calc
      ∑ k : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12,
          z k * x i * y j * (∑ l : Fin 12, c0 i j l * c0 k l m)
        = ∑ i : Fin 12, ∑ k : Fin 12, ∑ j : Fin 12,
            z k * x i * y j * (∑ l : Fin 12, c0 i j l * c0 k l m) := Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
            z k * x i * y j * (∑ l : Fin 12, c0 i j l * c0 k l m) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
            x i * y j * z k * (∑ l : Fin 12, c0 i j l * c0 k l m) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
  rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hj := jacR_c0_all i j k m
  simp only [jacR, Finset.sum_add_distrib] at hj
  calc
    x i * y j * z k * (∑ l : Fin 12, c0 j k l * c0 i l m) +
        x i * y j * z k * (∑ l : Fin 12, c0 k i l * c0 j l m) +
        x i * y j * z k * (∑ l : Fin 12, c0 i j l * c0 k l m)
      = x i * y j * z k *
          ((∑ l : Fin 12, c0 j k l * c0 i l m) +
           (∑ l : Fin 12, c0 k i l * c0 j l m) +
           (∑ l : Fin 12, c0 i j l * c0 k l m)) := by ring
    _ = 0 := by rw [hj, mul_zero]

private lemma commutator_c0_vanish :
    ∀ (m : ℕ) (x : Fin (m + 1) → Vector 12) (k : Fin 12), k.val < m →
      OMA.S_mo_480555.commutator c0 m x k = 0
  | 0, _, _, hk => by omega
  | m + 1, x, k, hk => by
    simp only [OMA.S_mo_480555.commutator, bracket]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i.val < m
    · rw [commutator_c0_vanish m (fun t => x t.castSucc) i hi, zero_mul, zero_mul]
    · rw [c0_eq_zero_of_ge i j k (Or.inl (by omega)), mul_zero]

private lemma c0_nilpotent : NilpotentLieBracket c0 := by
  refine ⟨bracket_c0_self, bracket_c0_jacobi, fun x => ?_⟩
  funext k
  exact commutator_c0_vanish 12 x k k.isLt

/-! ## Part 2: Polymorphic bracket, Vergne basis change, and continuity -/

def bracketR {R : Type} [CommRing R] (c : Tensor R 12) (x y : Fin 12 → R) : Fin 12 → R :=
  fun k => ∑ i : Fin 12, ∑ j : Fin 12, x i * y j * c i j k

def commutatorR {R : Type} [CommRing R] (c : Tensor R 12) :
    (m : ℕ) → (Fin (m + 1) → (Fin 12 → R)) → (Fin 12 → R)
  | 0, x => x 0
  | m + 1, x => bracketR c (commutatorR c m (fun i => x i.castSucc)) (x (Fin.last (m + 1)))

def stdBasis {R : Type} [CommRing R] (i : Fin 12) : Fin 12 → R := Pi.single i 1

def vergneVec {R : Type} [CommRing R] (c : Tensor R 12) : ℕ → (Fin 12 → R)
  | 0 => stdBasis 0
  | 1 => stdBasis 1
  | m + 2 => bracketR c (stdBasis 0) (vergneVec c (m + 1))

def vergneMat {R : Type} [CommRing R] (c : Tensor R 12) : Matrix (Fin 12) (Fin 12) R :=
  Matrix.of (fun i j => vergneVec c i.val j)

def transTensor {R : Type} [Field R] (c : Tensor R 12) : Tensor R 12 :=
  let M := vergneMat c
  let invM := (M.det)⁻¹ • M.adjugate
  fun i j m => ∑ a : Fin 12, bracketR c (vergneVec c i.val) (vergneVec c j.val) a * invM a m

def castTensor (q : Tensor ℚ 12) : Tensor ℝ 12 :=
  fun i j k => (q i j k : ℝ)

private lemma bracketR_zero_left {R : Type} [CommRing R] (c : Tensor R 12) (y : Fin 12 → R) :
    bracketR c 0 y = 0 := by
  funext k; simp [bracketR]

private lemma bracketR_zero_right {R : Type} [CommRing R] (c : Tensor R 12) (x : Fin 12 → R) :
    bracketR c x 0 = 0 := by
  funext k; simp [bracketR]

private lemma bracketR_add_left {R : Type} [CommRing R] (c : Tensor R 12) (x₁ x₂ y : Fin 12 → R) :
    bracketR c (x₁ + x₂) y = bracketR c x₁ y + bracketR c x₂ y := by
  funext k
  simp only [bracketR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma bracketR_add_right {R : Type} [CommRing R] (c : Tensor R 12) (x y₁ y₂ : Fin 12 → R) :
    bracketR c x (y₁ + y₂) = bracketR c x y₁ + bracketR c x y₂ := by
  funext k
  simp only [bracketR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma bracketR_smul_left {R : Type} [CommRing R] (c : Tensor R 12) (r : R)
    (x y : Fin 12 → R) : bracketR c (r • x) y = r • bracketR c x y := by
  funext k
  simp only [bracketR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma bracketR_smul_right {R : Type} [CommRing R] (c : Tensor R 12) (r : R)
    (x y : Fin 12 → R) : bracketR c x (r • y) = r • bracketR c x y := by
  funext k
  simp only [bracketR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma bracketR_neg_left {R : Type} [CommRing R] (c : Tensor R 12) (x y : Fin 12 → R) :
    bracketR c (-x) y = -bracketR c x y := by
  have h : -x = (-1 : R) • x := by ext i; simp
  rw [h, bracketR_smul_left]
  ext i; simp

private lemma bracketR_neg_right {R : Type} [CommRing R] (c : Tensor R 12) (x y : Fin 12 → R) :
    bracketR c x (-y) = -bracketR c x y := by
  have h : -y = (-1 : R) • y := by ext i; simp
  rw [h, bracketR_smul_right]
  ext i; simp

private lemma bracketR_stdBasis {R : Type} [CommRing R] (c : Tensor R 12) (i j k : Fin 12) :
    bracketR c (stdBasis i) (stdBasis j) k = c i j k := by
  simp [bracketR, stdBasis, Pi.single_apply]

private lemma bracketR_cast (q : Tensor ℚ 12) (x y : Fin 12 → ℚ) (k : Fin 12) :
    bracketR (R := ℝ) (castTensor q) (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) k =
      ((bracketR (R := ℚ) q x y k : ℚ) : ℝ) := by
  simp [bracketR, castTensor]

private lemma commutatorR_cast (q : Tensor ℚ 12) :
    ∀ (m : ℕ) (x : Fin (m + 1) → (Fin 12 → ℚ)) (k : Fin 12),
      commutatorR (R := ℝ) (castTensor q) m (fun t i => (x t i : ℝ)) k =
        ((commutatorR (R := ℚ) q m x k : ℚ) : ℝ)
  | 0, _, _ => rfl
  | m + 1, x, k => by
    simp only [commutatorR]
    have hih : commutatorR (R := ℝ) (castTensor q) m (fun i t => (x i.castSucc t : ℝ)) =
        fun t => ((commutatorR (R := ℚ) q m (fun i => x i.castSucc) t : ℚ) : ℝ) := by
      funext t
      exact commutatorR_cast q m (fun i => x i.castSucc) t
    rw [hih]
    exact bracketR_cast q _ _ k

private lemma vergneVec_cast (q : Tensor ℚ 12) :
    ∀ (n : ℕ) (k : Fin 12),
      vergneVec (R := ℝ) (castTensor q) n k = ((vergneVec (R := ℚ) q n k : ℚ) : ℝ)
  | 0, k => by
    simp only [vergneVec, stdBasis, Pi.single_apply]
    split_ifs <;> simp
  | 1, k => by
    simp only [vergneVec, stdBasis, Pi.single_apply]
    split_ifs <;> simp
  | m + 2, k => by
    simp only [vergneVec]
    have h0 : (stdBasis (R := ℝ) 0) = fun i => ((stdBasis (R := ℚ) 0 i : ℚ) : ℝ) := by
      funext i; simp only [stdBasis, Pi.single_apply]; split_ifs <;> simp
    have hih : vergneVec (R := ℝ) (castTensor q) (m + 1) =
        fun i => ((vergneVec (R := ℚ) q (m + 1) i : ℚ) : ℝ) := by
      funext i; exact vergneVec_cast q (m + 1) i
    rw [h0, hih]
    exact bracketR_cast q _ _ k

private lemma vergneMat_cast (q : Tensor ℚ 12) :
    vergneMat (R := ℝ) (castTensor q) = (Rat.castHom ℝ).mapMatrix (vergneMat (R := ℚ) q) := by
  ext i j
  simp [vergneMat, vergneVec_cast]

private lemma vergneMat_det_cast (q : Tensor ℚ 12) :
    (vergneMat (R := ℝ) (castTensor q)).det = ((vergneMat (R := ℚ) q).det : ℝ) := by
  rw [vergneMat_cast, ← RingHom.map_det]
  rfl

private lemma transTensor_cast (q : Tensor ℚ 12) (i j m : Fin 12) :
    transTensor (R := ℝ) (castTensor q) i j m = ((transTensor (R := ℚ) q i j m : ℚ) : ℝ) := by
  simp only [transTensor, Matrix.smul_apply, smul_eq_mul]
  have hdet : (vergneMat (R := ℝ) (castTensor q)).det = ((vergneMat (R := ℚ) q).det : ℝ) :=
    vergneMat_det_cast q
  have hadj : (vergneMat (R := ℝ) (castTensor q)).adjugate =
      (Rat.castHom ℝ).mapMatrix (vergneMat (R := ℚ) q).adjugate := by
    rw [vergneMat_cast, ← RingHom.map_adjugate]
  have hvi : vergneVec (R := ℝ) (castTensor q) i.val =
      fun a => ((vergneVec (R := ℚ) q i.val a : ℚ) : ℝ) := by
    funext a; exact vergneVec_cast q i.val a
  have hvj : vergneVec (R := ℝ) (castTensor q) j.val =
      fun a => ((vergneVec (R := ℚ) q j.val a : ℚ) : ℝ) := by
    funext a; exact vergneVec_cast q j.val a
  rw [hdet, hadj, hvi, hvj]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom,
    bracketR_cast, Rat.cast_sum, Rat.cast_mul, Rat.cast_inv]

/-- Basis-change intertwining maps for `transTensor c`. -/
def phiMap {R : Type} [Field R] (c : Tensor R 12) (x : Fin 12 → R) : Fin 12 → R :=
  fun a => ∑ i : Fin 12, x i * vergneMat c i a

def psiMap {R : Type} [Field R] (c : Tensor R 12) (y : Fin 12 → R) : Fin 12 → R :=
  let M := vergneMat c
  let invM := (M.det)⁻¹ • M.adjugate
  fun m => ∑ a : Fin 12, y a * invM a m

private lemma phiMap_stdBasis {R : Type} [Field R] (c : Tensor R 12) (i : Fin 12) :
    phiMap c (stdBasis i) = vergneVec c i.val := by
  funext a
  simp [phiMap, stdBasis, vergneMat, Pi.single_apply]

private lemma psiMap_zero {R : Type} [Field R] (c : Tensor R 12) : psiMap c 0 = 0 := by
  funext m; simp [psiMap]

private lemma psiMap_add {R : Type} [Field R] (c : Tensor R 12) (y₁ y₂ : Fin 12 → R) :
    psiMap c (y₁ + y₂) = psiMap c y₁ + psiMap c y₂ := by
  funext m
  simp only [psiMap, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma phiMap_psiMap {R : Type} [Field R] (c : Tensor R 12)
    (hdet : (vergneMat c).det ≠ 0) (y : Fin 12 → R) :
    phiMap c (psiMap c y) = y := by
  set M := vergneMat c
  set invM := (M.det)⁻¹ • M.adjugate
  have hmul : invM * M = 1 := by
    simp only [invM, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  funext b
  simp only [phiMap, psiMap]
  calc
    ∑ i : Fin 12, (∑ a : Fin 12, y a * invM a i) * M i b
      = ∑ i : Fin 12, ∑ a : Fin 12, y a * (invM a i * M i b) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin 12, ∑ i : Fin 12, y a * (invM a i * M i b) := Finset.sum_comm
    _ = ∑ a : Fin 12, y a * (invM * M) a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, Matrix.mul_apply]
    _ = ∑ a : Fin 12, y a * (1 : Matrix (Fin 12) (Fin 12) R) a b := by rw [hmul]
    _ = y b := by simp [Matrix.one_apply]

private lemma psiMap_phiMap {R : Type} [Field R] (c : Tensor R 12)
    (hdet : (vergneMat c).det ≠ 0) (x : Fin 12 → R) :
    psiMap c (phiMap c x) = x := by
  set M := vergneMat c
  set invM := (M.det)⁻¹ • M.adjugate
  have hmul : M * invM = 1 := by
    simp only [invM, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  funext m
  simp only [phiMap, psiMap]
  calc
    ∑ a : Fin 12, (∑ i : Fin 12, x i * M i a) * invM a m
      = ∑ a : Fin 12, ∑ i : Fin 12, x i * (M i a * invM a m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin 12, ∑ a : Fin 12, x i * (M i a * invM a m) := Finset.sum_comm
    _ = ∑ i : Fin 12, x i * (M * invM) i m := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Matrix.mul_apply]
    _ = ∑ i : Fin 12, x i * (1 : Matrix (Fin 12) (Fin 12) R) i m := by rw [hmul]
    _ = x m := by simp [Matrix.one_apply]

private lemma bracketR_transTensor {R : Type} [Field R] (c : Tensor R 12) (x y : Fin 12 → R) :
    bracketR (transTensor c) x y = psiMap c (bracketR c (phiMap c x) (phiMap c y)) := by
  set M := vergneMat c
  set invM := (M.det)⁻¹ • M.adjugate
  funext m
  simp only [bracketR, transTensor, psiMap, phiMap]
  -- Expand LHS sum over i, j, a
  have hlin : ∀ a : Fin 12,
      (∑ i : Fin 12, ∑ j : Fin 12, x i * y j *
          (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a)) =
      ∑ p : Fin 12, ∑ q : Fin 12,
        (∑ i : Fin 12, x i * M i p) * (∑ j : Fin 12, y j * M j q) * c p q a := by
    intro a
    calc
      ∑ i : Fin 12, ∑ j : Fin 12, x i * y j *
          (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a)
        = ∑ i : Fin 12, ∑ j : Fin 12, ∑ p : Fin 12, ∑ q : Fin 12,
            (x i * M i p) * (y j * M j q) * c p q a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            simp only [M, vergneMat, Matrix.of_apply]; ring
      _ = ∑ i : Fin 12, ∑ p : Fin 12, ∑ j : Fin 12, ∑ q : Fin 12,
            (x i * M i p) * (y j * M j q) * c p q a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12, ∑ q : Fin 12,
            (x i * M i p) * (y j * M j q) * c p q a := Finset.sum_comm
      _ = ∑ p : Fin 12, ∑ i : Fin 12, ∑ q : Fin 12, ∑ j : Fin 12,
            (x i * M i p) * (y j * M j q) * c p q a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 12, ∑ q : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12,
            (x i * M i p) * (y j * M j q) * c p q a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Fin 12, ∑ q : Fin 12,
            (∑ i : Fin 12, x i * M i p) * (∑ j : Fin 12, y j * M j q) * c p q a := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ i : Fin 12, ∑ j : Fin 12, x i * y j *
        (∑ a : Fin 12,
          (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a) *
            invM a m)
      = ∑ i : Fin 12, ∑ j : Fin 12, ∑ a : Fin 12,
          x i * y j *
            (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a) *
            invM a m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ i : Fin 12, ∑ a : Fin 12, ∑ j : Fin 12,
          x i * y j *
            (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a) *
            invM a m := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 12, ∑ i : Fin 12, ∑ j : Fin 12,
          x i * y j *
            (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a) *
            invM a m := Finset.sum_comm
    _ = ∑ a : Fin 12,
          (∑ i : Fin 12, ∑ j : Fin 12, x i * y j *
            (∑ p : Fin 12, ∑ q : Fin 12, vergneVec c i.val p * vergneVec c j.val q * c p q a)) *
            invM a m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a : Fin 12,
          (∑ p : Fin 12, ∑ q : Fin 12,
            (∑ i : Fin 12, x i * M i p) * (∑ j : Fin 12, y j * M j q) * c p q a) * invM a m := by
        refine Finset.sum_congr rfl fun a _ => by rw [hlin a]

private lemma commutatorR_transTensor {R : Type} [Field R] (c : Tensor R 12)
    (hdet : (vergneMat c).det ≠ 0) :
    ∀ (m : ℕ) (x : Fin (m + 1) → (Fin 12 → R)),
      commutatorR (transTensor c) m x = psiMap c (commutatorR c m (fun i => phiMap c (x i)))
  | 0, x => by
    simp only [commutatorR]
    exact (psiMap_phiMap c hdet (x 0)).symm
  | m + 1, x => by
    simp only [commutatorR]
    rw [commutatorR_transTensor c hdet m (fun i => x i.castSucc)]
    rw [bracketR_transTensor, phiMap_psiMap c hdet]

private lemma transTensor_filiform_step {R : Type} [Field R] (c : Tensor R 12)
    (hdet : (vergneMat c).det ≠ 0) (i : Fin 10) :
    bracketR (transTensor c) (stdBasis 0) (stdBasis ⟨i.val + 1, by omega⟩) =
      stdBasis ⟨i.val + 2, by omega⟩ := by
  rw [bracketR_transTensor, phiMap_stdBasis, phiMap_stdBasis]
  simp only [Fin.val_zero]
  have hstep : bracketR c (vergneVec c 0) (vergneVec c (i.val + 1)) = vergneVec c (i.val + 2) := rfl
  rw [hstep, ← phiMap_stdBasis c ⟨i.val + 2, by omega⟩, psiMap_phiMap c hdet]

/-! ### Value of `vergneMat c0` and `transTensor c0` -/

private lemma T0_zero_row :
    ∀ j k : Fin 12,
      T0 0 j k = if 1 ≤ j.val ∧ j.val ≤ 10 ∧ k.val = j.val + 1 then ⟨1, 0⟩ else zzero := by
  decide

private lemma c0_zero_row (j k : Fin 12) :
    c0 0 j k = if 1 ≤ j.val ∧ j.val ≤ 10 ∧ k.val = j.val + 1 then 1 else 0 := by
  change toReal (T0 0 j k) = _
  rw [T0_zero_row]
  split_ifs <;> simp [toReal, zzero]

private lemma bracketR_c0_zero (i : Fin 10) :
    bracketR c0 (stdBasis 0) (stdBasis ⟨i.val + 1, by omega⟩) =
      stdBasis ⟨i.val + 2, by omega⟩ := by
  funext k
  rw [bracketR_stdBasis, c0_zero_row]
  simp only [stdBasis, Pi.single_apply]
  by_cases hk : k = ⟨i.val + 2, by omega⟩
  · subst hk
    simp only [↓reduceIte]
    have hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 10 ∧ i.val + 2 = i.val + 1 + 1 := by omega
    simp [hcond]
  · have hne : k.val ≠ i.val + 2 := fun h => hk (Fin.ext h)
    have hcond : ¬ (1 ≤ i.val + 1 ∧ i.val + 1 ≤ 10 ∧ k.val = i.val + 1 + 1) := by omega
    simp only [hk, ↓reduceIte, hcond]

private lemma vergneVec_c0 : ∀ (n : ℕ) (hn : n < 12), vergneVec c0 n = stdBasis ⟨n, hn⟩
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hn => by
    simp only [vergneVec]
    rw [vergneVec_c0 (m + 1) (by omega)]
    exact bracketR_c0_zero ⟨m, by omega⟩

private lemma vergneMat_c0 : vergneMat c0 = 1 := by
  ext i j
  simp only [vergneMat, Matrix.of_apply, vergneVec_c0 i.val i.isLt, stdBasis, Pi.single_apply,
    Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

private lemma vergneMat_det_c0 : (vergneMat c0).det = 1 := by
  rw [vergneMat_c0, Matrix.det_one]

private lemma transTensor_c0 (i j m : Fin 12) : transTensor c0 i j m = c0 i j m := by
  simp only [transTensor, vergneMat_c0, Matrix.det_one, inv_one, one_smul, Matrix.adjugate_one,
    vergneVec_c0 i.val i.isLt, vergneVec_c0 j.val j.isLt, bracketR_stdBasis]
  simp [Matrix.one_apply]

/-! ### Continuity of `vergneMat`, `det`, and `transTensor` at `c0` -/

private lemma continuous_vergneVec :
    ∀ (n : ℕ) (k : Fin 12), Continuous (fun c : Tensor ℝ 12 => vergneVec c n k)
  | 0, _ => continuous_const
  | 1, _ => continuous_const
  | m + 2, k => by
    simp only [vergneVec, bracketR]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.mul (Continuous.mul continuous_const (continuous_vergneVec (m + 1) j)) ?_
    exact (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_vergneMat : Continuous (fun c : Tensor ℝ 12 => vergneMat c) :=
  continuous_matrix fun i j => continuous_vergneVec i.val j

private lemma continuous_vergneMat_det : Continuous (fun c : Tensor ℝ 12 => (vergneMat c).det) :=
  continuous_vergneMat.matrix_det

private lemma continuousAt_transTensor (i j m : Fin 12) :
    ContinuousAt (fun c : Tensor ℝ 12 => transTensor c i j m) c0 := by
  have heq : (fun c : Tensor ℝ 12 => transTensor c i j m) =
      fun c => ((vergneMat c).det)⁻¹ *
        ∑ a : Fin 12, bracketR c (vergneVec c i.val) (vergneVec c j.val) a *
          (vergneMat c).adjugate a m := by
    funext c
    simp only [transTensor, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [heq]
  refine ContinuousAt.mul ?_ ?_
  · refine continuous_vergneMat_det.continuousAt.inv₀ ?_
    rw [vergneMat_det_c0]; norm_num
  · refine Continuous.continuousAt ?_
    refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ ?_
    · simp only [bracketR]
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
      refine Continuous.mul (Continuous.mul (continuous_vergneVec i.val p)
          (continuous_vergneVec j.val q)) ?_
      exact (continuous_apply a).comp ((continuous_apply q).comp (continuous_apply p))
    · exact (continuous_apply m).comp ((continuous_apply a).comp
        continuous_vergneMat.matrix_adjugate)

/-! ## Part 3: Rational filiform lower central series and Pascal recursion -/

section RationalFiliform

variable (b : Tensor ℚ 12)

/-- Coordinate-based skew-symmetry, Jacobi, nilpotency, and filiform structure over `ℚ`. -/
structure RatFiliform : Prop where
  self_zero : ∀ x : Fin 12 → ℚ, bracketR b x x = 0
  jacobi : ∀ x y z : Fin 12 → ℚ,
    bracketR b x (bracketR b y z) + bracketR b y (bracketR b z x) +
      bracketR b z (bracketR b x y) = 0
  nilpotent : ∀ x : Fin 13 → (Fin 12 → ℚ), commutatorR b 12 x = 0
  filiform : ∀ i : Fin 10,
    bracketR b (stdBasis 0) (stdBasis ⟨i.val + 1, by omega⟩) = stdBasis ⟨i.val + 2, by omega⟩

private lemma bracketR_skew (hb : RatFiliform b) (x y : Fin 12 → ℚ) :
    bracketR b y x = -bracketR b x y := by
  have h := hb.self_zero (x + y)
  rw [bracketR_add_left, bracketR_add_right, bracketR_add_right,
    hb.self_zero x, hb.self_zero y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma b_diag_zero (hb : RatFiliform b) (i k : Fin 12) : b i i k = 0 := by
  have h := congrFun (hb.self_zero (stdBasis i)) k
  rwa [bracketR_stdBasis] at h

private lemma b_skew (hb : RatFiliform b) (i j k : Fin 12) : b j i k = -b i j k := by
  have h := congrFun (bracketR_skew b hb (stdBasis i) (stdBasis j)) k
  simpa [bracketR_stdBasis] using h

private lemma b_jacobi_coord (hb : RatFiliform b) (x y z m : Fin 12) :
    ∑ l : Fin 12, (b y z l * b x l m + b z x l * b y l m + b x y l * b z l m) = 0 := by
  have h := congrFun (hb.jacobi (stdBasis x) (stdBasis y) (stdBasis z)) m
  have hterm : ∀ p q r : Fin 12,
      bracketR b (stdBasis p) (bracketR b (stdBasis q) (stdBasis r)) m =
        ∑ l : Fin 12, b q r l * b p l m := by
    intro p q r
    have hqr : bracketR b (stdBasis q) (stdBasis r) = fun l => b q r l :=
      funext fun l => bracketR_stdBasis b q r l
    rw [hqr]
    simp only [bracketR, stdBasis, Pi.single_apply]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]
    · intro i _ hip
      simp [hip]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp only [Pi.add_apply, Pi.zero_apply, hterm] at h
  simpa only [Finset.sum_add_distrib] using h

/-- Lower central series submodules over `ℚ`. -/
def lcs : ℕ → Submodule ℚ (Fin 12 → ℚ)
  | 0 => ⊤
  | m + 1 => Submodule.span ℚ { w | ∃ u ∈ lcs m, ∃ v : Fin 12 → ℚ, w = bracketR b u v }

private lemma bracketR_mem_lcs {m : ℕ} {u : Fin 12 → ℚ} (hu : u ∈ lcs b m) (v : Fin 12 → ℚ) :
    bracketR b u v ∈ lcs b (m + 1) :=
  Submodule.subset_span ⟨u, hu, v, rfl⟩

private lemma bracketR_mem_lcs_right (hb : RatFiliform b) {m : ℕ} (v : Fin 12 → ℚ)
    {u : Fin 12 → ℚ} (hu : u ∈ lcs b m) : bracketR b v u ∈ lcs b (m + 1) := by
  rw [bracketR_skew b hb]
  exact Submodule.neg_mem _ (bracketR_mem_lcs b hu v)

private lemma lcs_le_span_commutator :
    ∀ m : ℕ, lcs b m ≤ Submodule.span ℚ (Set.range (commutatorR b m))
  | 0 => by
    intro v _
    exact Submodule.subset_span ⟨fun _ => v, rfl⟩
  | m + 1 => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, rfl⟩
    have hu' := lcs_le_span_commutator m hu
    refine Submodule.span_induction
      (p := fun w _ => bracketR b w v ∈ Submodule.span ℚ (Set.range (commutatorR b (m + 1))))
      ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨Fin.snoc (α := fun _ => Fin 12 → ℚ) x v, ?_⟩
      simp only [commutatorR, Fin.snoc_last]
      congr 1
      funext i
      simp [Fin.snoc_castSucc]
    · rw [bracketR_zero_left]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [bracketR_add_left]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [bracketR_smul_left]; exact Submodule.smul_mem _ r hx

private lemma lcs_twelve_eq_bot (hb : RatFiliform b) : lcs b 12 = ⊥ := by
  rw [eq_bot_iff]
  refine (lcs_le_span_commutator b 12).trans ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  simp [hb.nilpotent x]

private lemma lcs_succ_le : ∀ m : ℕ, lcs b (m + 1) ≤ lcs b m
  | 0 => le_top
  | m + 1 => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, rfl⟩
    exact bracketR_mem_lcs b (lcs_succ_le m hu) v

private lemma lcs_antitone {m n : ℕ} (h : m ≤ n) : lcs b n ≤ lcs b m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (lcs_succ_le b _).trans ih

private lemma lcs_eq_of_eq_succ {m : ℕ} (h : lcs b (m + 1) = lcs b m) :
    ∀ k : ℕ, lcs b (m + k) = lcs b m
  | 0 => rfl
  | k + 1 => by
    have ih := lcs_eq_of_eq_succ h k
    show lcs b ((m + k) + 1) = lcs b m
    simp only [lcs, ih]
    exact h

private lemma lcs_lt_of_ne_bot (hb : RatFiliform b) {m : ℕ} (hm : m < 12) (hne : lcs b m ≠ ⊥) :
    lcs b (m + 1) < lcs b m := by
  refine lt_of_le_of_ne (lcs_succ_le b m) fun heq => hne ?_
  have h12 := lcs_eq_of_eq_succ b heq (12 - m)
  rw [Nat.add_sub_of_le (le_of_lt hm), lcs_twelve_eq_bot b hb] at h12
  exact h12.symm

private lemma finrank_lcs_one_le_ten (hb : RatFiliform b) :
    Module.finrank ℚ (lcs b 1) ≤ 10 := by
  by_contra hgt
  push Not at hgt
  have htop_dim : Module.finrank ℚ (Fin 12 → ℚ) = 12 := Module.finrank_fin_fun ℚ
  have hne_top : lcs b 1 ≠ ⊤ := by
    intro heq
    have h0 : lcs b 0 ≠ ⊥ := by
      intro hbot
      have : (stdBasis (R := ℚ) 0) ∈ (⊥ : Submodule ℚ (Fin 12 → ℚ)) := hbot ▸ trivial
      have h00 := congrFun ((Submodule.mem_bot ℚ).mp this) 0
      simp [stdBasis] at h00
    exact (ne_of_lt (lcs_lt_of_ne_bot b hb (by omega) h0)) heq
  have hlt12 : Module.finrank ℚ (lcs b 1) < 12 := by
    have hlt : lcs b 1 < ⊤ := lt_top_iff_ne_top.mpr hne_top
    simpa [htop_dim] using Submodule.finrank_lt_finrank_of_lt hlt
  have hdim11 : Module.finrank ℚ (lcs b 1) = 11 := by omega
  -- Pick w ∉ lcs b 1; then lcs b 1 ⊔ span {w} = ⊤
  have hex : ∃ w : Fin 12 → ℚ, w ∉ lcs b 1 := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun w _ => hall w)
  obtain ⟨w, hw⟩ := hex
  let U : Submodule ℚ (Fin 12 → ℚ) := lcs b 1 ⊔ Submodule.span ℚ {w}
  have hlt_sup : lcs b 1 < U :=
    lt_of_le_of_ne le_sup_left fun heq =>
      hw (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w)))
  have hdim_sup_gt : 11 < Module.finrank ℚ U := by
    rw [← hdim11]
    exact Submodule.finrank_lt_finrank_of_lt hlt_sup
  have hdim_sup_le : Module.finrank ℚ U ≤ 12 := by
    simpa [htop_dim] using Submodule.finrank_le U
  have hsup_top : U = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  -- Every bracket [x, y] lies in lcs b 2
  have hle2 : lcs b 1 ≤ lcs b 2 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, y, rfl⟩
    have hx : x ∈ U := hsup_top ▸ trivial
    have hy : y ∈ U := hsup_top ▸ trivial
    rw [Submodule.mem_sup] at hx hy
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := hx
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := hy
    rw [Submodule.mem_span_singleton] at hv₁ hv₂
    obtain ⟨a, rfl⟩ := hv₁
    obtain ⟨b', rfl⟩ := hv₂
    rw [bracketR_add_left, bracketR_add_right, bracketR_add_right, bracketR_smul_left,
      bracketR_smul_left, bracketR_smul_right, bracketR_smul_right,
      hb.self_zero w, smul_zero, smul_zero, add_zero]
    refine Submodule.add_mem _
      (Submodule.add_mem _ (bracketR_mem_lcs b hu₁ u₂)
        (Submodule.smul_mem _ b' (bracketR_mem_lcs b hu₁ w))) ?_
    exact Submodule.smul_mem _ a (bracketR_mem_lcs_right b hb w hu₂)
  have heq12 : lcs b 2 = lcs b 1 := le_antisymm (lcs_succ_le b 1) hle2
  have hbot1 : lcs b 1 = ⊥ := by
    have h12 := lcs_eq_of_eq_succ b heq12 11
    rw [show 1 + 11 = 12 from rfl, lcs_twelve_eq_bot b hb] at h12
    exact h12.symm
  rw [hbot1, finrank_bot] at hdim11
  omega

/-- Tail coordinate subspace `S m = { v | ∀ i ≤ m, v i = 0 }`. -/
def tailSub (m : ℕ) : Submodule ℚ (Fin 12 → ℚ) where
  carrier := { v | ∀ i : Fin 12, i.val ≤ m → v i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
  smul_mem' := fun r _ hv i hi => by simp [hv i hi]

private lemma finrank_tailSub (m : ℕ) (hm : m ≤ 10) :
    Module.finrank ℚ (tailSub m) = 11 - m := by
  let e : tailSub m ≃ₗ[ℚ] (Fin (11 - m) → ℚ) :=
    { toFun := fun v j => v.1 ⟨m + 1 + j.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun i => if h : m + 1 ≤ i.val then w ⟨i.val - (m + 1), by omega⟩ else 0,
         fun i hi => by simp [show ¬ m + 1 ≤ i.val by omega]⟩
      left_inv := fun v => by
        ext i
        by_cases h : m + 1 ≤ i.val
        · simp only [h, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (by dsimp; omega))
        · simp only [h, ↓reduceDIte]
          exact (v.2 i (by omega)).symm
      right_inv := fun w => by
        ext j
        have h : m + 1 ≤ m + 1 + j.val := by omega
        simp only [h, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega)) }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma stdBasis_mem_lcs (hb : RatFiliform b) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 10 → ∀ k : Fin 12, m + 1 ≤ k.val → stdBasis k ∈ lcs b m
  | 0, hm, _, _, _ => by omega
  | 1, _, _, k, hk => by
    have hk' : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk', ← hb.filiform ⟨k.val - 2, by omega⟩]
    exact bracketR_mem_lcs_right b hb (stdBasis 0) trivial
  | m + 2, _, hm, k, hk => by
    have hk' : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hprev : stdBasis ⟨(k.val - 2) + 1, by omega⟩ ∈ lcs b (m + 1) :=
      stdBasis_mem_lcs hb (m + 1) (by omega) (by omega) ⟨(k.val - 2) + 1, by omega⟩ (by dsimp; omega)
    rw [hk', ← hb.filiform ⟨k.val - 2, by omega⟩]
    exact bracketR_mem_lcs_right b hb (stdBasis 0) hprev

private lemma tailSub_le_lcs (hb : RatFiliform b) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 10) :
    tailSub m ≤ lcs b m := by
  intro v hv
  have hv_sum : v = ∑ i : Fin 12, v i • stdBasis i := by
    funext k
    simp [stdBasis, Pi.single_apply]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i.val ≤ m
  · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (stdBasis_mem_lcs b hb m hm1 hm2 i (by omega))

private lemma finrank_lcs_le (hb : RatFiliform b) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 10 → Module.finrank ℚ (lcs b m) ≤ 11 - m
  | 0, hm, _ => by omega
  | 1, _, _ => finrank_lcs_one_le_ten b hb
  | m + 2, _, hm => by
    have ih := finrank_lcs_le hb (m + 1) (by omega) (by omega)
    have hne : lcs b (m + 1) ≠ ⊥ := by
      intro hbot
      have h11 : stdBasis (R := ℚ) ⟨11, by omega⟩ ∈ lcs b (m + 1) :=
        stdBasis_mem_lcs b hb (m + 1) (by omega) (by omega) ⟨11, by omega⟩ (by dsimp; omega)
      rw [hbot, Submodule.mem_bot] at h11
      have := congrFun h11 ⟨11, by omega⟩
      simp [stdBasis] at this
    have hlt : Module.finrank ℚ (lcs b (m + 2)) < Module.finrank ℚ (lcs b (m + 1)) :=
      Submodule.finrank_lt_finrank_of_lt (lcs_lt_of_ne_bot b hb (by omega) hne)
    omega

private lemma lcs_eq_tailSub (hb : RatFiliform b) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 10) :
    lcs b m = tailSub m := by
  refine (Submodule.eq_of_le_of_finrank_le (tailSub_le_lcs b hb m hm1 hm2) ?_).symm
  rw [finrank_tailSub m hm2]
  exact finrank_lcs_le b hb m hm1 hm2

private lemma lcs_eleven_eq_bot (hb : RatFiliform b) : lcs b 11 = ⊥ := by
  have h10 : Module.finrank ℚ (lcs b 10) = 1 := by
    rw [lcs_eq_tailSub b hb 10 (by omega) (by omega), finrank_tailSub 10 (by omega)]
  have hne : lcs b 10 ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at h10; omega
  have hlt : Module.finrank ℚ (lcs b 11) < 1 := by
    rw [← h10]
    exact Submodule.finrank_lt_finrank_of_lt (lcs_lt_of_ne_bot b hb (by omega) hne)
  exact Submodule.finrank_eq_zero.mp (by omega)

private lemma lcs_bracket_mem (hb : RatFiliform b) :
    ∀ (q p : ℕ) {u v : Fin 12 → ℚ}, u ∈ lcs b p → v ∈ lcs b q →
      bracketR b u v ∈ lcs b (p + q + 1)
  | 0, p, _, v, hu, _ => bracketR_mem_lcs b hu v
  | q + 1, p, u, v, hu, hv => by
    refine Submodule.span_induction
      (p := fun w _ => bracketR b u w ∈ lcs b (p + (q + 1) + 1))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w, hw, z, rfl⟩
      have hj := hb.jacobi u w z
      have heq : bracketR b u (bracketR b w z) =
          bracketR b (bracketR b z u) w + bracketR b (bracketR b u w) z := by
        have h1 : bracketR b w (bracketR b z u) = -bracketR b (bracketR b z u) w :=
          bracketR_skew b hb _ _
        have h2 : bracketR b z (bracketR b u w) = -bracketR b (bracketR b u w) z :=
          bracketR_skew b hb _ _
        funext k
        have hk := congrFun hj k
        have h1k := congrFun h1 k
        have h2k := congrFun h2 k
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk h1k h2k ⊢
        linarith
      rw [heq]
      have hm1 : bracketR b (bracketR b z u) w ∈ lcs b (p + (q + 1) + 1) := by
        have hzu : bracketR b z u ∈ lcs b (p + 1) := bracketR_mem_lcs_right b hb z hu
        have h := lcs_bracket_mem hb q (p + 1) hzu hw
        rwa [show p + 1 + q + 1 = p + (q + 1) + 1 by omega] at h
      have hm2 : bracketR b (bracketR b u w) z ∈ lcs b (p + (q + 1) + 1) := by
        have huw : bracketR b u w ∈ lcs b (p + q + 1) := lcs_bracket_mem hb q p hu hw
        have h := bracketR_mem_lcs b huw z
        rwa [show p + q + 1 + 1 = p + (q + 1) + 1 by omega] at h
      exact Submodule.add_mem _ hm1 hm2
    · rw [bracketR_zero_right]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [bracketR_add_right]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [bracketR_smul_right]; exact Submodule.smul_mem _ r hx

private lemma b_last_zero (hb : RatFiliform b) (i k : Fin 12) : b i 11 k = 0 ∧ b 11 i k = 0 := by
  have h11 : stdBasis (R := ℚ) 11 ∈ lcs b 10 :=
    stdBasis_mem_lcs b hb 10 (by omega) (by omega) 11 (by omega)
  have hm : bracketR b (stdBasis i) (stdBasis 11) ∈ lcs b 11 :=
    bracketR_mem_lcs_right b hb (stdBasis i) h11
  rw [lcs_eleven_eq_bot b hb, Submodule.mem_bot] at hm
  have h1 : b i 11 k = 0 := by
    have := congrFun hm k; rwa [bracketR_stdBasis] at this
  exact ⟨h1, by rw [b_skew b hb, h1, neg_zero]⟩

private lemma b_zero_row (hb : RatFiliform b) (j k : Fin 12) :
    b 0 j k = if 1 ≤ j.val ∧ j.val ≤ 10 ∧ k.val = j.val + 1 then 1 else 0 := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    simp [b_diag_zero b hb]
  · by_cases hj11 : j.val = 11
    · have hj : j = 11 := Fin.ext hj11
      subst hj
      simp [(b_last_zero b hb 0 k).1]
    · have hfil := congrFun (hb.filiform ⟨j.val - 1, by omega⟩) k
      have hj' : (⟨(j.val - 1) + 1, by omega⟩ : Fin 12) = j := Fin.ext (by dsimp; omega)
      rw [hj', bracketR_stdBasis] at hfil
      rw [hfil]
      simp only [stdBasis, Pi.single_apply]
      by_cases hk : k.val = j.val + 1
      · have hk' : k = ⟨(j.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hk', show 1 ≤ j.val ∧ j.val ≤ 10 ∧ k.val = j.val + 1 by omega]
      · have hk' : k ≠ ⟨(j.val - 1) + 2, by omega⟩ := fun h =>
          hk (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hk', hk]

private lemma b_one_zero (hb : RatFiliform b) (j k : Fin 12) (hj : 2 ≤ j.val) (hk : k.val ≤ j.val) :
    b 1 j k = 0 := by
  by_cases hj11 : j.val = 11
  · have hj' : j = 11 := Fin.ext hj11
    subst hj'; exact (b_last_zero b hb 1 k).1
  · have hjm : stdBasis j ∈ lcs b (j.val - 1) :=
      stdBasis_mem_lcs b hb (j.val - 1) (by omega) (by omega) j (by omega)
    have hbr : bracketR b (stdBasis 1) (stdBasis j) ∈ lcs b j.val := by
      have h := bracketR_mem_lcs_right b hb (stdBasis 1) hjm
      rwa [show j.val - 1 + 1 = j.val by omega] at h
    rw [lcs_eq_tailSub b hb j.val (by omega) (by omega)] at hbr
    have h0 := hbr k hk
    rwa [bracketR_stdBasis] at h0

private lemma b_ge_two_zero (hb : RatFiliform b) (i j k : Fin 12)
    (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (hk : k.val < i.val + j.val) : b i j k = 0 := by
  by_cases hi11 : i.val = 11
  · have hi' : i = 11 := Fin.ext hi11; subst hi'; exact (b_last_zero b hb j k).2
  by_cases hj11 : j.val = 11
  · have hj' : j = 11 := Fin.ext hj11; subst hj'; exact (b_last_zero b hb i k).1
  have him : stdBasis i ∈ lcs b (i.val - 1) :=
    stdBasis_mem_lcs b hb (i.val - 1) (by omega) (by omega) i (by omega)
  have hjm : stdBasis j ∈ lcs b (j.val - 1) :=
    stdBasis_mem_lcs b hb (j.val - 1) (by omega) (by omega) j (by omega)
  have hbr : bracketR b (stdBasis i) (stdBasis j) ∈ lcs b (i.val + j.val - 1) := by
    have h := lcs_bracket_mem b hb (j.val - 1) (i.val - 1) him hjm
    rwa [show (i.val - 1) + (j.val - 1) + 1 = i.val + j.val - 1 by omega] at h
  by_cases h10 : i.val + j.val - 1 ≤ 10
  · rw [lcs_eq_tailSub b hb (i.val + j.val - 1) (by omega) h10] at hbr
    have h0 := hbr k (by omega)
    rwa [bracketR_stdBasis] at h0
  · have hbot : lcs b (i.val + j.val - 1) ≤ ⊥ :=
      (lcs_antitone b (by omega : 11 ≤ i.val + j.val - 1)).trans (le_of_eq (lcs_eleven_eq_bot b hb))
    have h0 := congrFun ((Submodule.mem_bot ℚ).mp (hbot hbr)) k
    rwa [bracketR_stdBasis] at h0

private lemma b_pascal (hb : RatFiliform b) (i j k : Fin 12)
    (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ 10)
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ 10)
    (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 10) :
    b i j k =
      b ⟨i.val + 1, by omega⟩ j ⟨k.val + 1, by omega⟩ +
      b i ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  have hj := b_jacobi_coord b hb 0 i j ⟨k.val + 1, by omega⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
  have h1 : (∑ l : Fin 12, b i j l * b 0 l ⟨k.val + 1, by omega⟩) = b i j k := by
    rw [Finset.sum_eq_single k]
    · rw [b_zero_row b hb]
      simp [show 1 ≤ k.val ∧ k.val ≤ 10 ∧ k.val + 1 = k.val + 1 by omega]
    · intro l _ hlk
      rw [b_zero_row b hb]
      have hne : k.val ≠ l.val := fun h => hlk (Fin.ext h.symm)
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  have h2 : (∑ l : Fin 12, b j 0 l * b i l ⟨k.val + 1, by omega⟩) =
      -b i ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
    · rw [b_skew b hb 0 j, b_zero_row b hb]
      simp [show 1 ≤ j.val ∧ j.val ≤ 10 by omega]
    · intro l _ hlj
      rw [b_skew b hb 0 j, b_zero_row b hb]
      have hne : l.val ≠ j.val + 1 := fun h => hlj (Fin.ext h)
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h3 : (∑ l : Fin 12, b 0 i l * b j l ⟨k.val + 1, by omega⟩) =
      -b ⟨i.val + 1, by omega⟩ j ⟨k.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · rw [b_zero_row b hb, b_skew b hb ⟨i.val + 1, by omega⟩ j]
      simp [show 1 ≤ i.val ∧ i.val ≤ 10 by omega]
    · intro l _ hli
      rw [b_zero_row b hb]
      have hne : l.val ≠ i.val + 1 := fun h => hli (Fin.ext h)
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [h1, h2, h3] at hj
  linarith

/-! ## Part 4: Weight-0 and Weight-1 polynomial elimination -/

private lemma rat_sq_ne_ten (r : ℚ) : r ^ 2 ≠ 10 := by
  intro h
  have hq : (r.num : ℚ) ^ 2 = 10 * (r.den : ℚ) ^ 2 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hr : (r.num : ℚ) = r * (r.den : ℚ) := by
      calc
        (r.num : ℚ) = (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) := (div_mul_cancel₀ _ hden).symm
        _ = r * (r.den : ℚ) := by rw [Rat.num_div_den]
    calc
      (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hr]
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
      _ = 10 * (r.den : ℚ) ^ 2 := by rw [h]
  have hz : r.num ^ 2 = 10 * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hq
  have hn : r.num.natAbs ^ 2 = 10 * r.den ^ 2 := by
    have h1 := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  set a := r.num.natAbs
  set d := r.den
  have hcop : Nat.Coprime a d := r.reduced
  have ha2 : 2 ∣ a := by
    have hmod : a % 2 = 0 := by
      have : (a * a) % 2 = 0 := by
        have hsq : a * a = 10 * (d * d) := by simpa [sq] using hn
        omega
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact h0
      · have : (a * a) % 2 = 1 := by rw [Nat.mul_mod, h1]
        omega
    exact Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨k, hk⟩ := ha2
  have hd2 : 2 ∣ d := by
    have hkd : 2 * k ^ 2 = 5 * d ^ 2 := by
      have h4 : 4 * k ^ 2 = 10 * d ^ 2 := by
        rw [hk] at hn; linarith
      omega
    have hmod : d % 2 = 0 := by
      have : (d * d) % 2 = 0 := by
        have hsq : 2 * (k * k) = 5 * (d * d) := by simpa [sq] using hkd
        omega
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · exact h0
      · have : (d * d) % 2 = 1 := by rw [Nat.mul_mod, h1]
        omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have h21 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ hd2
  omega

/-- Phase A: Weight-0 identities forced unconditionally by `J(1,2,3,6)`, `J(1,3,4,8)`, `J(1,4,5,10)`. -/
private lemma ratFiliform_weight0 (hb : RatFiliform b) :
    b 4 7 11 = -b 5 6 11 ∧
    b 3 8 11 = b 5 6 11 ∧
    b 2 9 11 = -b 5 6 11 ∧
    b 4 6 10 = 0 ∧ b 3 7 10 = 0 ∧ b 2 7 9 = 0 ∧
    b 3 5 8 = 0 ∧ b 2 6 8 = 0 ∧ b 3 4 7 = 0 ∧ b 2 3 5 = 0 ∧
    b 1 9 10 = b 1 10 11 - b 5 6 11 ∧
    b 1 7 8 = b 1 10 11 - b 5 6 11 ∧
    b 1 4 5 = b 1 10 11 - b 5 6 11 ∧
    b 1 3 4 = b 1 10 11 - b 5 6 11 ∧
    b 1 2 3 = b 1 10 11 - b 5 6 11 := by
  set u56 := b 5 6 11
  set u47 := b 4 7 11
  set u38 := b 3 8 11
  set u29 := b 2 9 11
  set u110 := b 1 10 11
  have pasc := b_pascal b hb
  have skew := b_skew b hb
  have diag := b_diag_zero b hb
  have z1 := b_one_zero b hb
  have z2 := b_ge_two_zero b hb
  have z11 := b_last_zero b hb
  have h46_10 : b 4 6 10 = u47 + u56 := by
    have := pasc 4 6 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h37_10 : b 3 7 10 = u38 + u47 := by
    have := pasc 3 7 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h28_10 : b 2 8 10 = u29 + u38 := by
    have := pasc 2 8 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h45_9 : b 4 5 9 = u47 + u56 := by
    have := pasc 4 5 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 5 10] at this; linarith only [this, h46_10]
  have h36_9 : b 3 6 9 = u38 + 2 * u47 + u56 := by
    have := pasc 3 6 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h46_10, h37_10]
  have h27_9 : b 2 7 9 = u29 + 2 * u38 + u47 := by
    have := pasc 2 7 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h37_10, h28_10]
  have h35_8 : b 3 5 8 = u38 + 3 * u47 + 2 * u56 := by
    have := pasc 3 5 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h45_9, h36_9]
  have h26_8 : b 2 6 8 = u29 + 3 * u38 + 3 * u47 + u56 := by
    have := pasc 2 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h36_9, h27_9]
  have h34_7 : b 3 4 7 = u38 + 3 * u47 + 2 * u56 := by
    have := pasc 3 4 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 4 8] at this; linarith only [this, h35_8]
  have h25_7 : b 2 5 7 = u29 + 4 * u38 + 6 * u47 + 3 * u56 := by
    have := pasc 2 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h35_8, h26_8]
  have h24_6 : b 2 4 6 = u29 + 5 * u38 + 9 * u47 + 5 * u56 := by
    have := pasc 2 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h34_7, h25_7]
  have h23_5 : b 2 3 5 = u29 + 5 * u38 + 9 * u47 + 5 * u56 := by
    have := pasc 2 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 3 6] at this; linarith only [this, h24_6]
  have h19_10 : b 1 9 10 = u29 + u110 := by
    have := pasc 1 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h18_9 : b 1 8 9 = b 2 8 10 + b 1 9 10 := by
    have := pasc 1 8 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h17_8 : b 1 7 8 = b 2 7 9 + b 1 8 9 := by
    have := pasc 1 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h16_7 : b 1 6 7 = b 2 6 8 + b 1 7 8 := by
    have := pasc 1 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h15_6 : b 1 5 6 = b 2 5 7 + b 1 6 7 := by
    have := pasc 1 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h14_5 : b 1 4 5 = b 2 4 6 + b 1 5 6 := by
    have := pasc 1 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h13_4 : b 1 3 4 = b 2 3 5 + b 1 4 5 := by
    have := pasc 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; exact this
  have h12_3 : b 1 2 3 = b 1 3 4 := by
    have := pasc 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 2 4] at this; linarith only [this]
  -- J(1, 2, 3, 6): only l = 5 (first) and l = 4 (middle) survive
  have hJ1236 : -b 1 3 4 * b 2 4 6 + b 2 3 5 * b 1 5 6 = 0 := by
    have hj := b_jacobi_coord b hb 1 2 3 6
    have hzero : ∀ l : Fin 12,
        (l ≠ 5 → b 2 3 l * b 1 l 6 = 0) ∧
        (l ≠ 4 → b 3 1 l * b 2 l 6 = 0) ∧
        (b 1 2 l * b 3 l 6 = 0) := by
      intro l
      refine ⟨fun hl => ?_, fun hl => ?_, ?_⟩
      · by_cases hlt : l.val < 5
        · rw [z2 2 3 l (by omega) (by omega) hlt, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 1 6).1, mul_zero]
          · have hge : 6 ≤ l.val := by
              have : l.val ≠ 5 := fun h => hl (Fin.ext h); omega
            rw [z1 l 6 (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 3
        · rw [skew 1 3 l, z1 3 l (by omega) hle, neg_zero, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 2 6).1, mul_zero]
          · have hge : 5 ≤ l.val := by
              have : l.val ≠ 4 := fun h => hl (Fin.ext h); omega
            rw [z2 2 l 6 (by omega) (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 2
        · rw [z1 2 l (by omega) hle, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 3 6).1, mul_zero]
          · by_cases hl3 : l.val = 3
            · have : l = 3 := Fin.ext hl3; subst this; rw [diag 3 6, mul_zero]
            · rw [z2 3 l 6 (by omega) (by omega) (by omega), mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    rw [Finset.sum_eq_single 5 (fun l _ hl => (hzero l).1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single 4 (fun l _ hl => (hzero l).2.1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_zero (fun l _ => (hzero l).2.2), skew 1 3 4] at hj
    linarith only [hj]
  have hw0_1 : u29 + 5 * u38 + 9 * u47 + 5 * u56 = 0 := by
    have hsq : -2 * (u29 + 5 * u38 + 9 * u47 + 5 * u56) ^ 2 = 0 := by
      have hid : -b 1 3 4 * b 2 4 6 + b 2 3 5 * b 1 5 6 =
          -2 * (u29 + 5 * u38 + 9 * u47 + 5 * u56) ^ 2 := by
        rw [h13_4, h14_5, h23_5, h24_6]; ring
      rw [hJ1236] at hid; linarith only [hid]
    have hsq' : (u29 + 5 * u38 + 9 * u47 + 5 * u56) ^ 2 = 0 := by linarith only [hsq]
    exact sq_eq_zero_iff.mp hsq'
  -- J(1, 3, 4, 8): only l = 7 (first) and l = 5 (middle) survive
  have hJ1348 : -b 1 4 5 * b 3 5 8 + b 3 4 7 * b 1 7 8 = 0 := by
    have hj := b_jacobi_coord b hb 1 3 4 8
    have hzero : ∀ l : Fin 12,
        (l ≠ 7 → b 3 4 l * b 1 l 8 = 0) ∧
        (l ≠ 5 → b 4 1 l * b 3 l 8 = 0) ∧
        (b 1 3 l * b 4 l 8 = 0) := by
      intro l
      refine ⟨fun hl => ?_, fun hl => ?_, ?_⟩
      · by_cases hlt : l.val < 7
        · rw [z2 3 4 l (by omega) (by omega) hlt, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 1 8).1, mul_zero]
          · have hge : 8 ≤ l.val := by
              have : l.val ≠ 7 := fun h => hl (Fin.ext h); omega
            rw [z1 l 8 (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 4
        · rw [skew 1 4 l, z1 4 l (by omega) hle, neg_zero, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 3 8).1, mul_zero]
          · have hge : 6 ≤ l.val := by
              have : l.val ≠ 5 := fun h => hl (Fin.ext h); omega
            rw [z2 3 l 8 (by omega) (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 3
        · rw [z1 3 l (by omega) hle, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 4 8).1, mul_zero]
          · by_cases hl4 : l.val = 4
            · have : l = 4 := Fin.ext hl4; subst this; rw [diag 4 8, mul_zero]
            · rw [z2 4 l 8 (by omega) (by omega) (by omega), mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    rw [Finset.sum_eq_single 7 (fun l _ hl => (hzero l).1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single 5 (fun l _ hl => (hzero l).2.1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_zero (fun l _ => (hzero l).2.2), skew 1 4 5] at hj
    linarith only [hj]
  have hw0_2 : u38 + 3 * u47 + 2 * u56 = 0 := by
    have hsq : 3 * (u38 + 3 * u47 + 2 * u56) ^ 2 = 0 := by
      have hdiff : b 1 4 5 - b 1 7 8 = -3 * (u38 + 3 * u47 + 2 * u56) := by
        rw [h14_5, h15_6, h16_7, h24_6, h25_7, h26_8]; linarith only [hw0_1]
      have hid : -b 1 4 5 * b 3 5 8 + b 3 4 7 * b 1 7 8 = -(b 1 4 5 - b 1 7 8) * b 3 5 8 := by
        rw [h34_7, h35_8]; ring
      rw [hJ1348, hdiff, h35_8] at hid
      have hid' : 0 = 3 * (u38 + 3 * u47 + 2 * u56) ^ 2 := by
        calc
          (0 : ℚ) = -(-3 * (u38 + 3 * u47 + 2 * u56)) * (u38 + 3 * u47 + 2 * u56) := hid
          _ = 3 * (u38 + 3 * u47 + 2 * u56) ^ 2 := by ring
      linarith only [hid']
    have hsq' : (u38 + 3 * u47 + 2 * u56) ^ 2 = 0 := by linarith only [hsq]
    exact sq_eq_zero_iff.mp hsq'
  -- J(1, 4, 5, 10): only l = 9 (first) and l = 6 (middle) survive
  have hJ14510 : -b 1 5 6 * b 4 6 10 + b 4 5 9 * b 1 9 10 = 0 := by
    have hj := b_jacobi_coord b hb 1 4 5 10
    have hzero : ∀ l : Fin 12,
        (l ≠ 9 → b 4 5 l * b 1 l 10 = 0) ∧
        (l ≠ 6 → b 5 1 l * b 4 l 10 = 0) ∧
        (b 1 4 l * b 5 l 10 = 0) := by
      intro l
      refine ⟨fun hl => ?_, fun hl => ?_, ?_⟩
      · by_cases hlt : l.val < 9
        · rw [z2 4 5 l (by omega) (by omega) hlt, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 1 10).1, mul_zero]
          · have hge : 10 ≤ l.val := by
              have : l.val ≠ 9 := fun h => hl (Fin.ext h); omega
            rw [z1 l 10 (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 5
        · rw [skew 1 5 l, z1 5 l (by omega) hle, neg_zero, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 4 10).1, mul_zero]
          · have hge : 7 ≤ l.val := by
              have : l.val ≠ 6 := fun h => hl (Fin.ext h); omega
            rw [z2 4 l 10 (by omega) (by omega) (by omega), mul_zero]
      · by_cases hle : l.val ≤ 4
        · rw [z1 4 l (by omega) hle, zero_mul]
        · by_cases h11 : l.val = 11
          · have : l = 11 := Fin.ext h11; subst this; rw [(z11 5 10).1, mul_zero]
          · by_cases hl5 : l.val = 5
            · have : l = 5 := Fin.ext hl5; subst this; rw [diag 5 10, mul_zero]
            · rw [z2 5 l 10 (by omega) (by omega) (by omega), mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    rw [Finset.sum_eq_single 9 (fun l _ hl => (hzero l).1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single 6 (fun l _ hl => (hzero l).2.1 hl) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_zero (fun l _ => (hzero l).2.2), skew 1 5 6] at hj
    linarith only [hj]
  have hw0_3 : u47 + u56 = 0 := by
    have hsq : -4 * (u47 + u56) ^ 2 = 0 := by
      have hdiff : b 1 5 6 - b 1 9 10 = 4 * (u47 + u56) := by
        rw [h15_6, h16_7, h17_8, h18_9, h25_7, h26_8, h27_9, h28_10]
        linarith only [hw0_1, hw0_2]
      have hid : -b 1 5 6 * b 4 6 10 + b 4 5 9 * b 1 9 10 = -(b 1 5 6 - b 1 9 10) * b 4 6 10 := by
        rw [h45_9, h46_10]; ring
      rw [hJ14510, hdiff, h46_10] at hid
      have hid' : 0 = -4 * (u47 + u56) ^ 2 := by
        calc
          (0 : ℚ) = -(4 * (u47 + u56)) * (u47 + u56) := hid
          _ = -4 * (u47 + u56) ^ 2 := by ring
      linarith only [hid']
    have hsq' : (u47 + u56) ^ 2 = 0 := by linarith only [hsq]
    exact sq_eq_zero_iff.mp hsq'
  have hu47 : u47 = -u56 := by linarith only [hw0_3]
  have hu38 : u38 = u56 := by linarith only [hw0_2, hu47]
  have hu29 : u29 = -u56 := by linarith only [hw0_1, hu38, hu47]
  refine ⟨hu47, hu38, hu29,
    by linarith only [h46_10, hu47],
    by linarith only [h37_10, hu38, hu47],
    by linarith only [h27_9, hu29, hu38, hu47],
    by linarith only [h35_8, hu38, hu47],
    by linarith only [h26_8, hu29, hu38, hu47],
    by linarith only [h34_7, hu38, hu47],
    by linarith only [h23_5, hu29, hu38, hu47],
    by linarith only [h19_10, hu29],
    by linarith only [h17_8, h18_9, h19_10, h27_9, h28_10, hu29, hu38, hu47],
    by linarith only [h14_5, h15_6, h16_7, h17_8, h18_9, h19_10,
      h24_6, h25_7, h26_8, h27_9, h28_10, hu29, hu38, hu47],
    by linarith only [h13_4, h14_5, h15_6, h16_7, h17_8, h18_9, h19_10,
      h23_5, h24_6, h25_7, h26_8, h27_9, h28_10, hu29, hu38, hu47],
    by linarith only [h12_3, h13_4, h14_5, h15_6, h16_7, h17_8, h18_9, h19_10,
      h23_5, h24_6, h25_7, h26_8, h27_9, h28_10, hu29, hu38, hu47]⟩

/-- Phase B: Key algebraic obstruction — no rational filiform algebra near `c0` exists. -/
private lemma ratFiliform_no_solution (hb : RatFiliform b)
    (h56 : b 5 6 11 ≠ 0)
    (h46 : b 4 6 11 ≠ 0)
    (hlin : 2 * b 3 7 11 + 3 * b 4 6 11 ≠ 0) : False := by
  obtain ⟨hu47, _, hu29, hz_46_10, hz_37_10, hz_27_9, hz_35_8, hz_26_8, hz_34_7, hz_23_5,
    h19_10', h17_8', h14_5', h13_4', h12_3'⟩ := ratFiliform_weight0 b hb
  set u56 := b 5 6 11
  set u110 := b 1 10 11
  set u46 := b 4 6 11
  set u37 := b 3 7 11
  set u28 := b 2 8 11
  set u19 := b 1 9 11
  have pasc := b_pascal b hb
  have skew := b_skew b hb
  have diag := b_diag_zero b hb
  have z1 := b_one_zero b hb
  have z2 := b_ge_two_zero b hb
  have z11 := b_last_zero b hb
  -- Phase B: Weight-1 entries expressed in (u46, u37, u28, u19)
  have h45_10 : b 4 5 10 = u46 := by
    have := pasc 4 5 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 5 11] at this; linarith only [this]
  have h36_10 : b 3 6 10 = u37 + u46 := by
    have := pasc 3 6 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h27_10 : b 2 7 10 = u28 + u37 := by
    have := pasc 2 7 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h18_10 : b 1 8 10 = u19 + u28 := by
    have := pasc 1 8 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this]
  have h35_9 : b 3 5 9 = u37 + 2 * u46 := by
    have := pasc 3 5 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h45_10, h36_10]
  have h26_9 : b 2 6 9 = u28 + 2 * u37 + u46 := by
    have := pasc 2 6 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h36_10, h27_10]
  have h17_9 : b 1 7 9 = u19 + 2 * u28 + u37 := by
    have := pasc 1 7 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h27_10, h18_10]
  have h34_8 : b 3 4 8 = u37 + 2 * u46 := by
    have := pasc 3 4 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 4 9] at this; linarith only [this, h35_9]
  have h25_8 : b 2 5 8 = u28 + 3 * u37 + 3 * u46 := by
    have := pasc 2 5 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h35_9, h26_9]
  have h16_8 : b 1 6 8 = u19 + 3 * u28 + 3 * u37 + u46 := by
    have := pasc 1 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h26_9, h17_9]
  have h24_7 : b 2 4 7 = u28 + 4 * u37 + 5 * u46 := by
    have := pasc 2 4 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h34_8, h25_8]
  have h15_7 : b 1 5 7 = u19 + 4 * u28 + 6 * u37 + 4 * u46 := by
    have := pasc 1 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h25_8, h16_8]
  have h23_6 : b 2 3 6 = u28 + 4 * u37 + 5 * u46 := by
    have := pasc 2 3 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 3 7] at this; linarith only [this, h24_7]
  have h14_6 : b 1 4 6 = u19 + 5 * u28 + 10 * u37 + 9 * u46 := by
    have := pasc 1 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h24_7, h15_7]
  have h13_5 : b 1 3 5 = u19 + 6 * u28 + 14 * u37 + 14 * u46 := by
    have := pasc 1 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; linarith only [this, h23_6, h14_6]
  have h12_4 : b 1 2 4 = u19 + 6 * u28 + 14 * u37 + 14 * u46 := by
    have := pasc 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 2 5] at this; linarith only [this, h13_5]
  -- Two weight-2 Pascal equalities that cancel weight-2 terms pairwise
  have h34_9 : b 3 4 9 = b 3 5 10 := by
    have := pasc 3 4 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 4 10] at this; linarith only [this]
  have h23_7 : b 2 3 7 = b 2 4 8 := by
    have := pasc 2 3 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp at this; rw [diag 3 8] at this; linarith only [this]
  -- Weight-1 Eq 1: J(1, 2, 7, 11) = 0
  have hJ12711 :
      b 2 7 10 * b 1 10 11 + (-b 1 7 8 * b 2 8 11 + -b 1 7 9 * b 2 9 11) +
        (b 1 2 3 * (-b 3 7 11) + b 1 2 4 * (-b 4 7 11)) = 0 := by
    have hj := b_jacobi_coord b hb 1 2 7 11
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    have hA : (∑ l : Fin 12, b 2 7 l * b 1 l 11) = b 2 7 10 * b 1 10 11 := by
      refine Finset.sum_eq_single 10 (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hlt : l.val < 9
      · rw [z2 2 7 l (by omega) (by omega) hlt, zero_mul]
      · by_cases hl9 : l.val = 9
        · have : l = 9 := Fin.ext hl9; subst this; rw [hz_27_9, zero_mul]
        · have : l = 11 := Fin.ext (by have : l.val ≠ 10 := fun h => hl (Fin.ext h); omega)
          subst this; rw [(z11 1 11).1, mul_zero]
    have hB : (∑ l : Fin 12, b 7 1 l * b 2 l 11) = -b 1 7 8 * b 2 8 11 + -b 1 7 9 * b 2 9 11 := by
      have hzero : ∀ l : Fin 12, l ≠ 8 → l ≠ 9 → b 7 1 l * b 2 l 11 = 0 := by
        intro l h8 h9
        by_cases hle : l.val ≤ 7
        · rw [skew 1 7 l, z1 7 l (by omega) hle, neg_zero, zero_mul]
        · by_cases hl11 : l.val = 11
          · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 2 11).1, mul_zero]
          · have hl10 : l = 10 := Fin.ext (by
              have : l.val ≠ 8 := fun h => h8 (Fin.ext h)
              have : l.val ≠ 9 := fun h => h9 (Fin.ext h); omega)
            subst hl10; rw [z2 2 10 11 (by omega) (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({8, 9} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (8 : Fin 12) ≠ 9), skew 1 7 8, skew 1 7 9]
    have hC : (∑ l : Fin 12, b 1 2 l * b 7 l 11) =
        b 1 2 3 * (-b 3 7 11) + b 1 2 4 * (-b 4 7 11) := by
      have hzero : ∀ l : Fin 12, l ≠ 3 → l ≠ 4 → b 1 2 l * b 7 l 11 = 0 := by
        intro l h3 h4
        by_cases hle : l.val ≤ 2
        · rw [z1 2 l (by omega) hle, zero_mul]
        · by_cases hl11 : l.val = 11
          · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 7 11).1, mul_zero]
          · by_cases hl7 : l.val = 7
            · have : l = 7 := Fin.ext hl7; subst this; rw [diag 7 11, mul_zero]
            · have hge : 5 ≤ l.val := by
                have : l.val ≠ 3 := fun h => h3 (Fin.ext h)
                have : l.val ≠ 4 := fun h => h4 (Fin.ext h); omega
              rw [z2 7 l 11 (by omega) (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({3, 4} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (3 : Fin 12) ≠ 4), skew 3 7 11, skew 4 7 11]
    rw [hA, hB, hC] at hj
    exact hj
  have hL : 2 * u19 + 9 * u28 + 16 * u37 + 14 * u46 = 0 := by
    have hprod : u56 * (2 * u19 + 9 * u28 + 16 * u37 + 14 * u46) = 0 := by
      have hrew : b 2 7 10 * b 1 10 11 + (-b 1 7 8 * b 2 8 11 + -b 1 7 9 * b 2 9 11) +
          (b 1 2 3 * (-b 3 7 11) + b 1 2 4 * (-b 4 7 11)) =
          u56 * (2 * u19 + 9 * u28 + 16 * u37 + 14 * u46) := by
        rw [h27_10, h17_8', h17_9, h12_3', h12_4, hu29, hu47]
        ring
      rw [hJ12711] at hrew; linarith only [hrew]
    exact (mul_eq_zero.mp hprod).resolve_left h56
  -- Weight-1 Eq 2: J(1, 3, 4, 10) = 0
  have hJ13410 :
      (b 3 4 8 * b 1 8 10 + b 3 4 9 * b 1 9 10) +
      (-b 1 4 5 * b 3 5 10 + -b 1 4 6 * b 3 6 10) +
      b 1 3 5 * b 4 5 10 = 0 := by
    have hj := b_jacobi_coord b hb 1 3 4 10
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    have hA : (∑ l : Fin 12, b 3 4 l * b 1 l 10) =
        b 3 4 8 * b 1 8 10 + b 3 4 9 * b 1 9 10 := by
      have hzero : ∀ l : Fin 12, l ≠ 8 → l ≠ 9 → b 3 4 l * b 1 l 10 = 0 := by
        intro l h8 h9
        by_cases hlt : l.val < 7
        · rw [z2 3 4 l (by omega) (by omega) hlt, zero_mul]
        · by_cases hl7 : l.val = 7
          · have : l = 7 := Fin.ext hl7; subst this; rw [hz_34_7, zero_mul]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 1 10).1, mul_zero]
            · have : l.val = 10 := by
                have : l.val ≠ 8 := fun h => h8 (Fin.ext h)
                have : l.val ≠ 9 := fun h => h9 (Fin.ext h); omega
              rw [z1 l 10 (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({8, 9} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (8 : Fin 12) ≠ 9)]
    have hB : (∑ l : Fin 12, b 4 1 l * b 3 l 10) =
        -b 1 4 5 * b 3 5 10 + -b 1 4 6 * b 3 6 10 := by
      have hzero : ∀ l : Fin 12, l ≠ 5 → l ≠ 6 → b 4 1 l * b 3 l 10 = 0 := by
        intro l h5 h6
        by_cases hle : l.val ≤ 4
        · rw [skew 1 4 l, z1 4 l (by omega) hle, neg_zero, zero_mul]
        · by_cases hl7 : l.val = 7
          · have : l = 7 := Fin.ext hl7; subst this; rw [hz_37_10, mul_zero]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 3 10).1, mul_zero]
            · have hge : 8 ≤ l.val := by
                have : l.val ≠ 5 := fun h => h5 (Fin.ext h)
                have : l.val ≠ 6 := fun h => h6 (Fin.ext h); omega
              rw [z2 3 l 10 (by omega) (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({5, 6} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (5 : Fin 12) ≠ 6), skew 1 4 5, skew 1 4 6]
    have hC : (∑ l : Fin 12, b 1 3 l * b 4 l 10) = b 1 3 5 * b 4 5 10 := by
      refine Finset.sum_eq_single 5 (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hle : l.val ≤ 3
      · rw [z1 3 l (by omega) hle, zero_mul]
      · by_cases hl4 : l.val = 4
        · have : l = 4 := Fin.ext hl4; subst this; rw [diag 4 10, mul_zero]
        · by_cases hl6 : l.val = 6
          · have : l = 6 := Fin.ext hl6; subst this; rw [hz_46_10, mul_zero]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 4 10).1, mul_zero]
            · have hge : 7 ≤ l.val := by
                have : l.val ≠ 5 := fun h => hl (Fin.ext h); omega
              rw [z2 4 l 10 (by omega) (by omega) (by omega), mul_zero]
    rw [hA, hB, hC] at hj
    exact hj
  have hM : 2 * u28 + 5 * u37 + 3 * u46 = 0 := by
    have hprod : -(2 * u37 + 3 * u46) * (2 * u28 + 5 * u37 + 3 * u46) = 0 := by
      have hrew : (b 3 4 8 * b 1 8 10 + b 3 4 9 * b 1 9 10) +
          (-b 1 4 5 * b 3 5 10 + -b 1 4 6 * b 3 6 10) + b 1 3 5 * b 4 5 10 -
          u46 * (2 * u19 + 9 * u28 + 16 * u37 + 14 * u46) =
          -(2 * u37 + 3 * u46) * (2 * u28 + 5 * u37 + 3 * u46) := by
        rw [h34_8, h18_10, h34_9, h19_10', h14_5', h14_6, h36_10, h13_5, h45_10]
        ring
      rw [hJ13410, hL] at hrew
      linarith only [hrew]
    have hprod' : (2 * u37 + 3 * u46) * (2 * u28 + 5 * u37 + 3 * u46) = 0 := by linarith only [hprod]
    exact (mul_eq_zero.mp hprod').resolve_left hlin
  -- Weight-1 Eq 3: J(1, 2, 3, 8) = 0
  have hJ1238 :
      (b 2 3 6 * b 1 6 8 + b 2 3 7 * b 1 7 8) +
      (-b 1 3 4 * b 2 4 8 + -b 1 3 5 * b 2 5 8) +
      b 1 2 4 * b 3 4 8 = 0 := by
    have hj := b_jacobi_coord b hb 1 2 3 8
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hj
    have hA : (∑ l : Fin 12, b 2 3 l * b 1 l 8) =
        b 2 3 6 * b 1 6 8 + b 2 3 7 * b 1 7 8 := by
      have hzero : ∀ l : Fin 12, l ≠ 6 → l ≠ 7 → b 2 3 l * b 1 l 8 = 0 := by
        intro l h6 h7
        by_cases hlt : l.val < 5
        · rw [z2 2 3 l (by omega) (by omega) hlt, zero_mul]
        · by_cases hl5 : l.val = 5
          · have : l = 5 := Fin.ext hl5; subst this; rw [hz_23_5, zero_mul]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 1 8).1, mul_zero]
            · have hge : 8 ≤ l.val := by
                have : l.val ≠ 6 := fun h => h6 (Fin.ext h)
                have : l.val ≠ 7 := fun h => h7 (Fin.ext h); omega
              rw [z1 l 8 (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({6, 7} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (6 : Fin 12) ≠ 7)]
    have hB : (∑ l : Fin 12, b 3 1 l * b 2 l 8) =
        -b 1 3 4 * b 2 4 8 + -b 1 3 5 * b 2 5 8 := by
      have hzero : ∀ l : Fin 12, l ≠ 4 → l ≠ 5 → b 3 1 l * b 2 l 8 = 0 := by
        intro l h4 h5
        by_cases hle : l.val ≤ 3
        · rw [skew 1 3 l, z1 3 l (by omega) hle, neg_zero, zero_mul]
        · by_cases hl6 : l.val = 6
          · have : l = 6 := Fin.ext hl6; subst this; rw [hz_26_8, mul_zero]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 2 8).1, mul_zero]
            · have hge : 7 ≤ l.val := by
                have : l.val ≠ 4 := fun h => h4 (Fin.ext h)
                have : l.val ≠ 5 := fun h => h5 (Fin.ext h); omega
              rw [z2 2 l 8 (by omega) (by omega) (by omega), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({4, 5} : Finset (Fin 12)))
          (fun l _ hl => hzero l (by simp at hl; exact hl.1) (by simp at hl; exact hl.2))]
      simp only [Finset.sum_pair (by decide : (4 : Fin 12) ≠ 5), skew 1 3 4, skew 1 3 5]
    have hC : (∑ l : Fin 12, b 1 2 l * b 3 l 8) = b 1 2 4 * b 3 4 8 := by
      refine Finset.sum_eq_single 4 (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hle : l.val ≤ 2
      · rw [z1 2 l (by omega) hle, zero_mul]
      · by_cases hl3 : l.val = 3
        · have : l = 3 := Fin.ext hl3; subst this; rw [diag 3 8, mul_zero]
        · by_cases hl5 : l.val = 5
          · have : l = 5 := Fin.ext hl5; subst this; rw [hz_35_8, mul_zero]
          · by_cases hl11 : l.val = 11
            · have : l = 11 := Fin.ext hl11; subst this; rw [(z11 3 8).1, mul_zero]
            · have hge : 6 ≤ l.val := by
                have : l.val ≠ 4 := fun h => hl (Fin.ext h); omega
              rw [z2 3 l 8 (by omega) (by omega) (by omega), mul_zero]
    rw [hA, hB, hC] at hj
    exact hj
  have hquad : 3 * u37 ^ 2 + 26 * u37 * u46 + 43 * u46 ^ 2 = 0 := by
    have hrew : 4 * ((b 2 3 6 * b 1 6 8 + b 2 3 7 * b 1 7 8) +
          (-b 1 3 4 * b 2 4 8 + -b 1 3 5 * b 2 5 8) + b 1 2 4 * b 3 4 8) -
          4 * (u37 + 2 * u46) * (2 * u19 + 9 * u28 + 16 * u37 + 14 * u46) +
          (6 * u28 + 25 * u37 + 35 * u46) * (2 * u28 + 5 * u37 + 3 * u46) =
          -(3 * u37 ^ 2 + 26 * u37 * u46 + 43 * u46 ^ 2) := by
      rw [h23_6, h16_8, h23_7, h17_8', h13_4', h13_5, h25_8, h12_4, h34_8]
      ring
    rw [hJ1238, hL, hM] at hrew
    linarith only [hrew]
  -- Contradict irrationality of √10 in ℚ
  have hsq10 : ((3 * u37 + 13 * u46) / (2 * u46)) ^ 2 = 10 := by
    have hden : (2 * u46 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) h46
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
    have hid : (3 * u37 + 13 * u46) ^ 2 - 10 * (2 * u46) ^ 2 =
        3 * (3 * u37 ^ 2 + 26 * u37 * u46 + 43 * u46 ^ 2) := by ring
    linarith only [hid, hquad]
  exact rat_sq_ne_ten _ hsq10

end RationalFiliform

/-! ## Part 5: Lifting a rational nilpotent tensor near `c0` and finishing the disproof -/

private lemma ratFiliform_of_near (q : Tensor ℚ 12)
    (hq : NilpotentLieBracket (castTensor q))
    (hdet : (vergneMat q).det ≠ 0) :
    RatFiliform (transTensor q) := by
  have hq_self : ∀ x : Fin 12 → ℚ, bracketR q x x = 0 := by
    intro x
    funext k
    have h := congrFun (hq.1 (fun i => (x i : ℝ))) k
    change bracketR (R := ℝ) (castTensor q) (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) k = 0 at h
    rw [bracketR_cast] at h
    exact Rat.cast_eq_zero.mp h
  have hq_jac : ∀ x y z : Fin 12 → ℚ,
      bracketR q x (bracketR q y z) + bracketR q y (bracketR q z x) +
        bracketR q z (bracketR q x y) = 0 := by
    intro x y z
    funext k
    have h := congrFun (hq.2.1 (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) (fun i => (z i : ℝ))) k
    simp only [Pi.add_apply, Pi.zero_apply] at h
    have hb : ∀ u v : Fin 12 → ℚ,
        bracket (castTensor q) (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) =
          fun m => ((bracketR (R := ℚ) q u v m : ℚ) : ℝ) :=
      fun u v => funext fun m => bracketR_cast q u v m
    rw [hb y z, hb z x, hb x y, hb x _, hb y _, hb z _] at h
    have hcast : ((bracketR q x (bracketR q y z) k + bracketR q y (bracketR q z x) k +
        bracketR q z (bracketR q x y) k : ℚ) : ℝ) = 0 := by
      simpa using h
    exact Rat.cast_eq_zero.mp hcast
  have hq_nil : ∀ x : Fin 13 → (Fin 12 → ℚ), commutatorR q 12 x = 0 := by
    intro x
    funext k
    have h := congrFun (hq.2.2 (fun t i => (x t i : ℝ))) k
    change commutatorR (R := ℝ) (castTensor q) 12 (fun t i => (x t i : ℝ)) k = 0 at h
    rw [commutatorR_cast] at h
    exact Rat.cast_eq_zero.mp h
  refine ⟨?_, ?_, ?_, transTensor_filiform_step q hdet⟩
  · intro x
    rw [bracketR_transTensor, hq_self, psiMap_zero]
  · intro x y z
    rw [bracketR_transTensor, bracketR_transTensor, bracketR_transTensor,
      bracketR_transTensor, bracketR_transTensor, bracketR_transTensor,
      phiMap_psiMap q hdet, phiMap_psiMap q hdet, phiMap_psiMap q hdet,
      ← psiMap_add, ← psiMap_add, hq_jac, psiMap_zero]
  · intro x
    rw [commutatorR_transTensor q hdet, hq_nil, psiMap_zero]

private lemma T0_5_6_11 : T0 5 6 11 = ⟨1, 0⟩ := by decide
private lemma T0_4_6_11 : T0 4 6 11 = ⟨6, 0⟩ := by decide
private lemma T0_3_7_11 : T0 3 7 11 = ⟨-26, 4⟩ := by decide

private lemma witness_prod_ne_zero :
    (vergneMat c0).det * transTensor c0 5 6 11 * transTensor c0 4 6 11 *
      (2 * transTensor c0 3 7 11 + 3 * transTensor c0 4 6 11) ≠ 0 := by
  rw [vergneMat_det_c0, transTensor_c0, transTensor_c0, transTensor_c0]
  have h56 : c0 5 6 11 = 1 := by
    change toReal (T0 5 6 11) = 1
    rw [T0_5_6_11]; simp [toReal]
  have h46 : c0 4 6 11 = 6 := by
    change toReal (T0 4 6 11) = 6
    rw [T0_4_6_11]; simp [toReal]
  have h37 : c0 3 7 11 = -26 + 4 * Real.sqrt 10 := by
    change toReal (T0 3 7 11) = -26 + 4 * Real.sqrt 10
    rw [T0_3_7_11]; simp [toReal]
  rw [h56, h46, h37]
  intro h
  have hlin : 2 * (-26 + 4 * Real.sqrt 10) + 3 * 6 = 0 := by linarith
  have hsq : (8 * Real.sqrt 10) ^ 2 = (34 : ℝ) ^ 2 := by
    have : 8 * Real.sqrt 10 = 34 := by linarith
    rw [this]
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma main_disproof :
    ¬ (∀ (d : ℕ) (c : Tensor ℝ d), NilpotentLieBracket c →
      ∀ ε : ℝ, 0 < ε → ∃ q : Tensor ℚ d,
        NilpotentLieBracket (fun i j k => (q i j k : ℝ)) ∧
          ∀ i j k, |c i j k - (q i j k : ℝ)| < ε) := by
  intro hmain
  let F : Tensor ℝ 12 → ℝ := fun c =>
    (vergneMat c).det * transTensor c 5 6 11 * transTensor c 4 6 11 *
      (2 * transTensor c 3 7 11 + 3 * transTensor c 4 6 11)
  have hF_cont : ContinuousAt F c0 := by
    refine ContinuousAt.mul
      (ContinuousAt.mul
        (ContinuousAt.mul continuous_vergneMat_det.continuousAt (continuousAt_transTensor 5 6 11))
        (continuousAt_transTensor 4 6 11))
      (ContinuousAt.add (ContinuousAt.mul continuousAt_const (continuousAt_transTensor 3 7 11))
        (ContinuousAt.mul continuousAt_const (continuousAt_transTensor 4 6 11)))
  have hF0 : F c0 ≠ 0 := witness_prod_ne_zero
  have hpos : 0 < |F c0| := abs_pos.mpr hF0
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hF_cont |F c0| hpos
  obtain ⟨q, hq_nil, hq_close⟩ := hmain 12 c0 c0_nilpotent ε hε
  have hdist : dist (castTensor q) c0 < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro j
    rw [dist_pi_lt_iff hε]
    intro k
    rw [Real.dist_eq, abs_sub_comm]
    exact hq_close i j k
  have hFq_ne : F (castTensor q) ≠ 0 := by
    have hlt := hball hdist
    rw [Real.dist_eq] at hlt
    intro h0
    rw [h0, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  have hdetR : (vergneMat (castTensor q)).det ≠ 0 := by
    intro h; apply hFq_ne; simp [F, h]
  have h56R : transTensor (castTensor q) 5 6 11 ≠ 0 := by
    intro h; apply hFq_ne; simp [F, h]
  have h46R : transTensor (castTensor q) 4 6 11 ≠ 0 := by
    intro h; apply hFq_ne; simp [F, h]
  have hlinR : 2 * transTensor (castTensor q) 3 7 11 + 3 * transTensor (castTensor q) 4 6 11 ≠ 0 := by
    intro h; apply hFq_ne; simp [F, h]
  have hdetQ : (vergneMat q).det ≠ 0 := by
    intro h; apply hdetR; rw [vergneMat_det_cast, h, Rat.cast_zero]
  have h56Q : transTensor q 5 6 11 ≠ 0 := by
    intro h; apply h56R; rw [transTensor_cast, h, Rat.cast_zero]
  have h46Q : transTensor q 4 6 11 ≠ 0 := by
    intro h; apply h46R; rw [transTensor_cast, h, Rat.cast_zero]
  have hlinQ : 2 * transTensor q 3 7 11 + 3 * transTensor q 4 6 11 ≠ 0 := by
    intro h; apply hlinR
    rw [transTensor_cast, transTensor_cast]
    have hcast : ((2 * transTensor q 3 7 11 + 3 * transTensor q 4 6 11 : ℚ) : ℝ) = 0 := by
      rw [h, Rat.cast_zero]
    simpa using hcast
  exact ratFiliform_no_solution (transTensor q)
    (ratFiliform_of_near q hq_nil hdetQ) h56Q h46Q hlinQ

end OMA.Mo480555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480555.main) := by
  exact OMA.Mo480555.main_disproof
