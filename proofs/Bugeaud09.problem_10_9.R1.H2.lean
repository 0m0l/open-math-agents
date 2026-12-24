import OMAReductions.R_Bugeaud09_problem_10_9_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Bugeaud09_problem_10_9_R1.H2 states the same proposition as OMA.R_Mahler32_mahler_conjecture_R1.H2,
-- solved in proofs/Mahler32.mahler_conjecture.R1.H2.lean (LTS 6f3dfab). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f3dfab6ec7020ac95e31cc96f925a70adfe24c4/proofs/Mahler32.mahler_conjecture.R1.H2.lean (via LTS Wiki)

/-! A Z-number bounds the oscillation infimum by one half. -/

open Filter

namespace FractionalOscillation

private noncomputable def f (x : ℝ) (n : ℕ) := Int.fract (x * (3/2 : ℝ)^n)

private lemma lower (x : ℝ) : IsBoundedUnder (· ≥ ·) atTop (f x) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => Int.fract_nonneg _)⟩

private lemma upper (x : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f x) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun _ => (Int.fract_lt_one _).le)⟩

theorem bound (x : ℝ) (hx : IsZNumber x) : Mahler32.Ω (3/2) ≤ 1/2 := by
  let T := {v : ℝ | ∃ y : ℝ, ∃ _ : 0 < y, limsup (f y) atTop - liminf (f y) atTop = v}
  have hT : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact sub_nonneg.mpr (liminf_le_limsup (upper y) (lower y))
  change sInf T ≤ _
  apply (csInf_le hT (show limsup (f x) atTop - liminf (f x) atTop ∈ T from
    ⟨x,hx.1,rfl⟩)).trans
  have hi : limsup (f x) atTop ≤ 1/2 :=
    limsup_le_of_le (lower x).isCoboundedUnder_le
      ((eventually_ge_atTop 1).mono fun n hn => (hx.2 n hn).le)
  have lo : 0 ≤ liminf (f x) atTop :=
    le_liminf_of_le (upper x).isCoboundedUnder_ge (Eventually.of_forall fun _ => Int.fract_nonneg _)
  exact (sub_le_self _ lo).trans hi

end FractionalOscillation

theorem OMA.solution : OMA.R_Bugeaud09_problem_10_9_R1.H2 := by
  intro h x hx
  exact h.not_ge (FractionalOscillation.bound x hx)
