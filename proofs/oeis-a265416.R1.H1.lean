import OMAReductions.R_oeis_a265416_R1

namespace OMA.PiOrbitBound

open OMA.S_oeis_a265416

private def scaledFloor (a x : ℕ) : ℕ := a * x / 100000000

private def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else scaledFloor 177245385 x + 1

private def stableFloor (x : ℕ) : Bool :=
  decide (x % 2 = 0 ∨ scaledFloor 177245385 x = scaledFloor 177245386 x)

private theorem sqrtPi_bounds :
    (177245385 : ℝ) / 100000000 < Real.sqrt Real.pi ∧
      Real.sqrt Real.pi < (177245386 : ℝ) / 100000000 := by
  have hn := Real.sqrt_nonneg Real.pi
  have hsq := Real.sq_sqrt Real.pi_pos.le
  constructor
  · nlinarith [Real.pi_gt_d20]
  · nlinarith [Real.pi_lt_d20]

private theorem scaledFloor_bounds (a x : ℕ) :
    (scaledFloor a x : ℝ) ≤ (a : ℝ) * x / 100000000 ∧
      (a : ℝ) * x / 100000000 < (scaledFloor a x : ℝ) + 1 := by
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
    exact_mod_cast Nat.div_mul_le_self (a * x) 100000000
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 100000000)).mp
      (Nat.lt_succ_self (scaledFloor a x))

private theorem agrees {x : ℕ} (hx : stableFloor x = true) : T x = step x := by
  by_cases he : x % 2 = 0
  · have he' : Even x := Nat.even_iff.mpr he
    simp [T, step, he, he']
  have hne : ¬ Even x := fun h => he (Nat.even_iff.mp h)
  have eq : scaledFloor 177245385 x = scaledFloor 177245386 x :=
    (of_decide_eq_true hx).resolve_left he
  rw [T, if_neg hne, step, if_neg he]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  have ha := (scaledFloor_bounds 177245385 x).1
  have hb := (scaledFloor_bounds 177245386 x).2
  rw [← eq] at hb
  have lower := mul_le_mul_of_nonneg_right sqrtPi_bounds.1.le (Nat.cast_nonneg x)
  have upper := mul_le_mul_of_nonneg_right sqrtPi_bounds.2.le (Nat.cast_nonneg x)
  constructor <;> linarith [ha, hb, lower, upper]

/-- The starting values up to 100 and all additional states reached from them. -/
private def states : List ℕ :=
  List.range 101 ++
    [102, 105, 109, 111, 112, 116, 118, 119, 122, 123, 125, 126, 130, 133, 134, 136,
     137, 138, 141, 144, 148, 150, 151, 153, 155, 158, 162, 165, 166, 169, 172, 175,
     176, 180, 187, 191, 194, 197, 203, 211, 219, 222, 229, 236, 243, 244, 250, 260,
     268, 272, 275, 276, 293, 300, 306, 311, 332, 339, 345, 350, 360, 374, 382, 389,
     406, 431, 458, 488, 520, 533, 552, 601, 612, 690, 764, 916, 945, 1066, 1675,
     1832, 2067, 2969, 3664, 4134, 5263, 8268, 9329, 16536]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem certificate :
    states.all (fun x => stableFloor x && (states.contains (step x)) && decide (x ≤ 16536)) = true := by
  decide +kernel

private theorem closes {x : ℕ} (hx : x ∈ states) : T x ∈ states ∧ x ≤ 16536 := by
  have h := List.all_eq_true.mp certificate x hx
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rw [agrees h.1.1]
  exact ⟨h.1.2, h.2⟩

private theorem start_mem {n : ℕ} (hb : n ≤ 100) : n ∈ states := by
  apply List.mem_append_left
  exact List.mem_range.mpr (Nat.lt_succ_of_le hb)

theorem bounded {n : ℕ} (hb : n ≤ 100) : ∀ k : ℕ, T^[k] n ≤ 16536 := by
  have stays (k : ℕ) : T^[k] n ∈ states := by
    induction k with
    | zero => exact start_mem hb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (closes ih).1
  exact fun k => (closes (stays k)).2

end OMA.PiOrbitBound

theorem OMA.solution : OMA.R_oeis_a265416_R1.H1 := by
  intro n hb _
  exact ⟨16536, OMA.PiOrbitBound.bounded hb⟩
