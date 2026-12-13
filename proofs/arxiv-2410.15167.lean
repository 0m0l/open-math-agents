import OMAStatements.S_arxiv_2410_15167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
    have e : algebraMap S A (b i.1) * a i.2 * (algebraMap S A (bDual j.1) * aDual j.2) =
        (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      rw [Algebra.smul_def, map_mul]
      ring
    rw [e, LinearMap.map_smul, ha, smul_eq_mul]
    by_cases h2 : i.2 = j.2
    · rw [if_pos h2, mul_one, hb]
      by_cases h1 : i.1 = j.1
      · rw [if_pos h1, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h))]
    · rw [if_neg h2, mul_zero, map_zero, if_neg (fun h => h2 (congrArg Prod.snd h))]
