import FormalConjectures.ErdosProblems.«507»

/-!
SPDX-License-Identifier: Apache-2.0
Existing strip proof by Left to Solve contributors, including @jacklarmer and @science-prince.
Scale the horizontal coordinates by n/8 and use integer floors to identify the strips.
-/

open Asymptotics Filter Finset EuclideanGeometry

theorem OMA.solution : type_of% @Erdos507.erdos_507.variants.upper_trivial := by
  classical
  apply IsBigO.of_bound 12
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg, Real.norm_of_nonneg (by positivity)]
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨S, ⟨hS, hball, _⟩, rfl⟩
    have hcoord {p} (hp : p ∈ S) (i : Fin 2) : |p i| ≤ 1 :=
      (Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball hp)
    let sc (p : ℝ²) : ℝ := (p 0 + 1) * ((n : ℝ) / 8)
    obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := Icc 0 ⌊(n : ℝ) / (4 : ℕ)⌋) (f := fun p => ⌊sc p⌋) (n := 2)
      (fun p hp => by
        have := abs_le.mp (hcoord hp 0)
        exact mem_Icc.2 ⟨Int.floor_nonneg.2 (mul_nonneg (by linarith) (by positivity)),
          Int.floor_mono (by dsimp [sc]; nlinarith)⟩)
      (by rw [Int.floor_div_natCast, Int.floor_natCast, Int.card_Icc, hS]; omega)
    obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin 3) (s := S.filter (fun x => ⌊sc x⌋ = j)) (by simpa using Nat.succ_le_of_lt hj)
    have hpF (i : Fin 3) := mem_filter.mp (hp (Set.mem_range_self i))
    have h (i j l : Fin 3) : |(p i 0 - p j 0) * p l 1| ≤ 8 / n := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hcoord (hpF l).1 1)).trans ?_
      have h := Int.abs_sub_lt_one_of_floor_eq_floor ((hpF i).2.trans (hpF j).2.symm)
      simp only [sc, ← sub_mul, add_sub_add_right_eq_sub, abs_mul,
        abs_of_nonneg (show 0 ≤ (n : ℝ) / 8 by positivity)] at h
      rw [le_div_iff₀ hnpos]
      linarith
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨p, p.injective, fun i => (hpF i).1, rfl⟩) ?_
    · rintro _ ⟨_, _, _, rfl⟩
      positivity
    simp [triangle_area_eq_det, Matrix.det_fin_three]
    simp only [abs_le, div_eq_mul_inv] at h ⊢
    constructor <;> linarith [h 0 2 1, h 1 0 2, h 2 1 0]
  · exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ =>
      h ▸ Real.sInf_nonneg fun _ ⟨_, _, _, h'⟩ => h' ▸ abs_nonneg _
