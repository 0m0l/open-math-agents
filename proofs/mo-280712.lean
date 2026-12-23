import OMAStatements.S_mo_280712
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

namespace OMA.Mo280712

private theorem radial_deriv (k : ℕ) (a b : ℂ) (r : ℝ) :
    deriv (fun x : ℝ => a * (x : ℂ) ^ k * b) r =
      a * ((k : ℂ) * (r : ℂ) ^ (k - 1)) * b := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.pow_apply, mul_one] using
    (((Complex.ofRealCLM.hasDerivAt (x := r)).pow k).const_mul a |>.mul_const b).deriv

private theorem radial (k : ℕ) (a b : ℂ) (r : ℝ) :
    (r : ℂ) ^ 2 * deriv (fun s => deriv (fun x : ℝ => a * (x : ℂ) ^ k * b) s) r +
      (r : ℂ) * deriv (fun x : ℝ => a * (x : ℂ) ^ k * b) r =
      (k : ℂ) ^ 2 * (a * (r : ℂ) ^ k * b) := by
  simp only [radial_deriv, ← mul_assoc a]
  cases k with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp <;> ring
      | succ k =>
          simp [Nat.cast_succ, pow_succ]
          ring

private theorem angular_hasDerivAt (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * Complex.exp (b * (y : ℂ)))
      ((a * Complex.exp (b * (x : ℂ))) * b) x := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_assoc] using
    (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b).cexp.const_mul a)

private theorem cast_natAbs_sq (n : ℤ) :
    (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
  simpa only [Int.cast_pow, Int.cast_natCast] using
    congrArg (fun z : ℤ => (z : ℂ)) (Int.natAbs_sq n)

private theorem modes (n : ℤ) (a : ℂ) (r θ : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ρ φ =>
      a * (ρ : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)
    (r : ℂ) ^ 2 * deriv (fun s => deriv (fun ρ => u ρ θ) s) r +
      (r : ℂ) * deriv (fun ρ => u ρ θ) r +
      deriv (fun s => deriv (fun φ => u r φ) s) θ = 0 ∧
      deriv (fun ρ : ℝ => (ρ : ℂ) ^ n.natAbs) 1 = (n.natAbs : ℂ) := by
  dsimp only
  constructor
  · rw [radial]
    simp only [mul_right_comm (n : ℂ) _ Complex.I,
      fun x => (angular_hasDerivAt (a * (r : ℂ) ^ n.natAbs) ((n : ℂ) * Complex.I) x).deriv]
    rw [((angular_hasDerivAt _ _ θ).mul_const _).deriv, cast_natAbs_sq]
    have hi := Complex.I_sq
    linear_combination
      ((n : ℂ) ^ 2 * (a * (r : ℂ) ^ n.natAbs) *
        Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))) * hi
  · simpa only [one_mul, mul_one, Complex.ofReal_one, one_pow] using
      radial_deriv n.natAbs 1 1 1

end OMA.Mo280712

theorem OMA.solution : type_of% @OMA.S_mo_280712.main := by
  refine ⟨OMA.Mo280712.modes, ?_⟩
  intro c hc
  let A (n : ℤ) := (1 + (n.natAbs : ℝ)) * ‖c n‖ ^ 2
  let B (n : ℤ) := (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2
  let C (n : ℤ) := ((n.natAbs : ℝ) * ‖c n‖) ^ 2
  let D (n : ℤ) := (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2
  change Summable A at hc
  change (Summable B ↔ Summable C) ∧
    (Summable B → Summable D ∧ (∑' n, D n) ≤ 2 * ∑' n, B n)
  have hsquare (n : ℤ) : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_sq n)
  have hs : Summable (fun n => ‖c n‖ ^ 2) :=
    hc.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
  have hsplit : B = fun n => ‖c n‖ ^ 2 + C n := by
    funext n
    dsimp [B, C]
    rw [← hsquare n]
    ring
  have hbound (n : ℤ) : D n ≤ 2 * B n := by
    dsimp [D, B]
    rw [← hsquare n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ((n.natAbs : ℝ) - 1)]) (sq_nonneg _)
  constructor
  · constructor
    · intro hb
      exact hb.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
        rw [hsplit]
        exact le_add_of_nonneg_left (sq_nonneg _))
    · intro hC
      rw [hsplit]
      exact hs.add hC
  · intro hb
    have hD : Summable D :=
      (hb.mul_left 2).of_nonneg_of_le (fun n => by dsimp [D]; positivity) hbound
    exact ⟨hD, (hD.tsum_le_tsum hbound (hb.mul_left 2)).trans_eq (hb.tsum_mul_left 2)⟩
