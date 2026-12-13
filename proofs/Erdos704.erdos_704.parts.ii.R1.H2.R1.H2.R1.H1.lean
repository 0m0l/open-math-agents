import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic

open Erdos704 SimpleGraph

private theorem grid (n : ℕ) : (unitDistanceGraph n).chromaticNumber ≠ ⊤ := by
  let s : ℝ := n + 1
  have hs : 0 < s := by unfold s; positivity
  let c (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ZMod (n + 3) :=
    (⌊s * x i⌋ : ℤ)
  suffices C : Nonempty ((unitDistanceGraph n).Coloring (Fin n → ZMod (n + 3))) from
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, C.some.colorable⟩
  refine ⟨Coloring.mk c ?_⟩
  intro x y h e
  change dist x y = 1 at h
  have bound (i : Fin n) : dist (x i) (y i) ^ 2 ≤ (1 / s) ^ 2 := by
    have d := PiLp.dist_apply_le x y i
    rw [h, Real.dist_eq, abs_le] at d
    have a := Int.floor_le (s * x i)
    have b := Int.lt_floor_add_one (s * x i)
    have u := Int.floor_le (s * y i)
    have v := Int.lt_floor_add_one (s * y i)
    have same : ⌊s * x i⌋ = ⌊s * y i⌋ := by
      have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (n + 3)).mp (congrFun e i)
      by_contra ne
      have dvabs : (↑(n + 3 : ℕ) : ℤ) ∣ |⌊s * y i⌋ - ⌊s * x i⌋| := by
        rcases le_total 0 (⌊s * y i⌋ - ⌊s * x i⌋) with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rwa [abs_of_nonpos h0, dvd_neg]
      have l := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) dvabs
      have r : (n : ℝ) + 3 ≤ |(⌊s * y i⌋ : ℝ) - (⌊s * x i⌋ : ℝ)| := by exact_mod_cast l
      have p := mul_le_mul_of_nonneg_left d.1 hs.le
      have q := mul_le_mul_of_nonneg_left d.2 hs.le
      rw [le_abs] at r
      unfold s at *
      rcases r with r | r <;> linarith
    rw [same] at a b
    apply pow_le_pow_left₀ dist_nonneg
    rw [Real.dist_eq, abs_le, ← neg_div, le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> linarith
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← EuclideanSpace.dist_sq_eq, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < s ^ 2)] at t
  unfold s at t
  nlinarith

private theorem increasing : Monotone (fun n => (unitDistanceGraph n).chromaticNumber) := by
  apply monotone_nat_of_le_succ
  intro n
  let f (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i => x i))
  apply chromaticNumber_mono_of_hom (G := unitDistanceGraph n)
    (G' := unitDistanceGraph (n + 1)) ⟨f, ?_⟩
  intro x y h
  change dist x y = 1 at h
  change dist (f x) (f y) = 1
  have eq : dist (f x) (f y) ^ 2 = dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
    simp [f]
  rw [h] at eq
  nlinarith [dist_nonneg (x := f x) (y := f y)]

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro k
    have hc := colorable_of_chromaticNumber_ne_top (grid (k ^ 2))
    change (1 : ℝ) ≤ ((unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)
    exact_mod_cast (show 1 ≤ (unitDistanceGraph (k ^ 2)).chromaticNumber.toNat from ENat.toNat_pos hc.chromaticNumber_pos.ne' (grid _))
  · intro i j hij
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (increasing (Nat.pow_le_pow_left hij 2)) (grid _))
