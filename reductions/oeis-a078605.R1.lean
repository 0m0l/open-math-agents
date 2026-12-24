import OMAStatements.S_oeis_a078605

namespace OMA.R_oeis_a078605_R1

def H1 : Prop :=
  ∃ ν : ℝ,
    Filter.Tendsto (fun n : ℕ =>
      Real.log ((OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
        ((OMA.S_oeis_a078605.walks n).card : ℝ)) / (2 * Real.log (n : ℝ)))
      Filter.atTop (nhds ν)

def H2 : Prop :=
  ∀ ν : ℝ,
    Filter.Tendsto (fun n : ℕ =>
      Real.log ((OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
        ((OMA.S_oeis_a078605.walks n).card : ℝ)) / (2 * Real.log (n : ℝ)))
      Filter.atTop (nhds ν) →
    ∃ D : ℝ, 0 < D ∧
      Filter.Tendsto (fun n : ℕ =>
        (OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
          ((OMA.S_oeis_a078605.walks n).card * Real.rpow (n : ℝ) (2 * ν)))
        Filter.atTop (nhds D)

section Helpers

private def straightWalk (n : ℕ) : Fin n → OMA.S_oeis_a078605.Step :=
  fun _ => ((0 : Fin 3), true)

private theorem position_straightWalk_zero {n : ℕ} (k : Fin (n + 1)) :
    OMA.S_oeis_a078605.position (straightWalk n) k 0 = (k.val : ℤ) := by
  unfold OMA.S_oeis_a078605.position straightWalk OMA.S_oeis_a078605.direction
  simp only [Finset.sum_apply, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun i : Fin n => i.val < k.val).card = k.val := by
    have heq : (Finset.univ.filter fun i : Fin n => i.val < k.val).image Fin.val =
        Finset.range k.val := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hm
        have hmn : m < n := Nat.lt_of_lt_of_le hm (Nat.lt_succ_iff.mp k.isLt)
        exact ⟨⟨m, hmn⟩, hm, rfl⟩
    have hcard_img :
        ((Finset.univ.filter fun i : Fin n => i.val < k.val).image Fin.val).card =
          (Finset.univ.filter fun i : Fin n => i.val < k.val).card :=
      Finset.card_image_of_injective _ Fin.val_injective
    rw [← hcard_img, heq, Finset.card_range]
  exact_mod_cast hcard

private theorem straightWalk_mem (n : ℕ) :
    straightWalk n ∈ OMA.S_oeis_a078605.walks n := by
  simp only [OMA.S_oeis_a078605.walks, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ _ => rfl, ?_⟩
  intro k1 k2 hk
  have h0 := congrFun hk 0
  rw [position_straightWalk_zero, position_straightWalk_zero] at h0
  exact Fin.ext (by exact_mod_cast h0)

private theorem walks_card_pos (n : ℕ) :
    0 < (OMA.S_oeis_a078605.walks n).card :=
  Finset.card_pos.mpr ⟨straightWalk n, straightWalk_mem n⟩

private theorem totalSquaredDisplacement_ge_sq (n : ℕ) :
    n ^ 2 ≤ OMA.S_oeis_a078605.totalSquaredDisplacement n := by
  unfold OMA.S_oeis_a078605.totalSquaredDisplacement
  calc n ^ 2
      = (OMA.S_oeis_a078605.position (straightWalk n) (Fin.last n) 0).natAbs ^ 2 := by
        rw [position_straightWalk_zero]
        simp [Fin.last]
    _ ≤ Finset.univ.sum fun axis : Fin 3 =>
          (OMA.S_oeis_a078605.position (straightWalk n) (Fin.last n) axis).natAbs ^ 2 :=
        Finset.single_le_sum
          (f := fun axis : Fin 3 =>
            (OMA.S_oeis_a078605.position (straightWalk n) (Fin.last n) axis).natAbs ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 3))
    _ ≤ (OMA.S_oeis_a078605.walks n).sum fun w =>
          Finset.univ.sum fun axis : Fin 3 =>
            (OMA.S_oeis_a078605.position w (Fin.last n) axis).natAbs ^ 2 :=
        Finset.single_le_sum
          (f := fun w => Finset.univ.sum fun axis : Fin 3 =>
            (OMA.S_oeis_a078605.position w (Fin.last n) axis).natAbs ^ 2)
          (fun _ _ => Nat.zero_le _) (straightWalk_mem n)

private theorem msd_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
      ((OMA.S_oeis_a078605.walks n).card : ℝ) := by
  apply div_pos
  · have hge : 1 ≤ OMA.S_oeis_a078605.totalSquaredDisplacement n := by
      have hsq : 1 ≤ n ^ 2 := by nlinarith
      exact le_trans hsq (totalSquaredDisplacement_ge_sq n)
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hge
  · exact_mod_cast walks_card_pos n

private theorem walks_one_eq : OMA.S_oeis_a078605.walks 1 = {straightWalk 1} := by
  ext w
  constructor
  · intro hw
    simp only [OMA.S_oeis_a078605.walks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_singleton]
    funext i
    have hi : i.val = 0 := by omega
    exact hw.1 i hi
  · intro hw
    simp only [Finset.mem_singleton] at hw
    rw [hw]
    exact straightWalk_mem 1

private theorem walks_one_card : (OMA.S_oeis_a078605.walks 1).card = 1 := by
  rw [walks_one_eq]
  simp

private theorem totalSquaredDisplacement_one :
    OMA.S_oeis_a078605.totalSquaredDisplacement 1 = 1 := by
  unfold OMA.S_oeis_a078605.totalSquaredDisplacement
  rw [walks_one_eq, Finset.sum_singleton]
  have h0 : OMA.S_oeis_a078605.position (straightWalk 1) (Fin.last 1) 0 = 1 := by
    rw [position_straightWalk_zero]; simp [Fin.last]
  have h1 : OMA.S_oeis_a078605.position (straightWalk 1) (Fin.last 1) 1 = 0 := by
    unfold OMA.S_oeis_a078605.position straightWalk OMA.S_oeis_a078605.direction
    simp
  have h2 : OMA.S_oeis_a078605.position (straightWalk 1) (Fin.last 1) 2 = 0 := by
    unfold OMA.S_oeis_a078605.position straightWalk OMA.S_oeis_a078605.direction
    simp
  rw [Fin.sum_univ_three, h0, h1, h2]
  norm_num

private theorem flory_exponent_unique {ν1 ν2 : ℝ}
    (h1 : Filter.Tendsto (fun n : ℕ =>
      Real.log ((OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
        ((OMA.S_oeis_a078605.walks n).card : ℝ)) / (2 * Real.log (n : ℝ)))
      Filter.atTop (nhds ν1))
    (h2 : Filter.Tendsto (fun n : ℕ =>
      Real.log ((OMA.S_oeis_a078605.totalSquaredDisplacement n : ℝ) /
        ((OMA.S_oeis_a078605.walks n).card : ℝ)) / (2 * Real.log (n : ℝ)))
      Filter.atTop (nhds ν2)) :
    ν1 = ν2 :=
  tendsto_nhds_unique h1 h2

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078605.main := by
  intro h1 h2
  rcases h1 with ⟨ν, hν⟩
  rcases h2 ν hν with ⟨D, hD, htd⟩
  exact ⟨ν, D, hD, htd⟩

end OMA.R_oeis_a078605_R1
