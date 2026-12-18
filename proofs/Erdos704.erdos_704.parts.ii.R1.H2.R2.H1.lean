import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H1 := by
  intro n r
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  have hmpos : (0 : ℝ) < m := by rw [hm]; positivity
  have key : ∀ a : ℝ, 0 ≤ a → a < r →
      ((min (⌊a * m⌋).toNat (r * m) : ℕ) : ℤ) = ⌊a * m⌋ := by
    intro a h0 h1
    have h2 : 0 ≤ ⌊a * m⌋ := Int.floor_nonneg.mpr (by positivity)
    have h3 : ⌊a * m⌋ < ((r * m : ℕ) : ℤ) := by
      rw [Int.floor_lt]; push_cast
      exact mul_lt_mul_of_pos_right h1 hmpos
    have : (⌊a * m⌋).toNat < r * m := by omega
    rw [min_eq_left this.le]; omega
  refine ⟨_, SimpleGraph.Coloring.colorable (α := Fin n → Fin (r * m + 1))
    (SimpleGraph.Coloring.mk (fun x i => ⟨min (⌊x.1 i * m⌋).toNat (r * m),
      Nat.lt_succ_of_le (min_le_right _ _)⟩) ?_)⟩
  intro x y hadj hcol
  have hd : dist x.1 y.1 = 1 := hadj
  have hlt : ∀ i, |x.1 i - y.1 i| < 1 / (m : ℝ) := by
    intro i
    have e := congrArg Fin.val (congrFun hcol i)
    have e2 : ((min (⌊x.1 i * m⌋).toNat (r * m) : ℕ) : ℤ) =
        ((min (⌊y.1 i * m⌋).toNat (r * m) : ℕ) : ℤ) := by exact_mod_cast e
    rw [key _ (x.2 i).1 (x.2 i).2, key _ (y.2 i).1 (y.2 i).2] at e2
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e2
    rw [← sub_mul, abs_mul, abs_of_pos hmpos] at h1
    rw [lt_div_iff₀ hmpos]; exact h1
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one] at hd
  simp only [Real.dist_eq, sq_abs] at hd
  have hs : ∑ i, (x.1 i - y.1 i) ^ 2 ≤ n * (1 / (m : ℝ)) ^ 2 := by
    calc ∑ i, (x.1 i - y.1 i) ^ 2 ≤ ∑ _i : Fin n, (1 / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => sq_le_sq.mpr (by
            rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]; exact (hlt i).le))
      _ = n * (1 / (m : ℝ)) ^ 2 := by simp
  have hn : (n : ℝ) < (m : ℝ) ^ 2 := by rw [hm]; push_cast; nlinarith
  have : (n : ℝ) * (1 / (m : ℝ)) ^ 2 < 1 := by
    have : (n : ℝ) * (1 / (m : ℝ)) ^ 2 = n / (m : ℝ) ^ 2 := by ring
    rw [this]; exact (div_lt_one (by positivity)).mpr hn
  linarith
