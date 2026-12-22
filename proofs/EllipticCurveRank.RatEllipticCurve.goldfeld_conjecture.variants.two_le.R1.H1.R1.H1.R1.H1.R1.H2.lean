import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @YevhenDiachenko0
-- Proof: the cast a -> (a : Z) is injective and sends each counted a in 1..H to a nonzero
-- squarefree d with |d| <= H and P d; the target set is finite (inside Icc (-H) H).

namespace OMA.P_GoldfeldTwoLeR1H2

theorem h2 : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro P _ H
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ)), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun d hd => ?_)
    ((Set.finite_Icc (-(H : ℤ)) H).subset fun d hd => abs_le.1 hd.1.2)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_Icc] at hd
  obtain ⟨a, ⟨⟨h1, h2⟩, hsq, _, hP⟩, rfl⟩ := hd
  refine ⟨⟨by exact_mod_cast (show a ≠ 0 by omega), ?_⟩, Int.squarefree_natCast.2 hsq, hP⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast h2

end OMA.P_GoldfeldTwoLeR1H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_GoldfeldTwoLeR1H2.h2
