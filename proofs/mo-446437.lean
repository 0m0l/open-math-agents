import OMAStatements.S_mo_446437
import Mathlib
-- Credit: @pankajarm

open Polynomial

lemma w97_gal_le3 (p : ℚ[X]) (hp : p.natDegree ≤ 3) : Group.IsSolvable p.Gal := by
  classical
  have : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hinj := Polynomial.Gal.galActionHom_injective p p.SplittingField
  have hcard : Nat.card (p.rootSet p.SplittingField) ≤ 3 :=
    (ncard_rootSet_le p _).trans hp
  have hdvd : Nat.card p.Gal ∣ 6 := by
    have h1 := Subgroup.card_dvd_of_injective _ hinj
    rw [Nat.card_perm] at h1
    refine h1.trans ?_
    interval_cases (Nat.card (p.rootSet p.SplittingField)) <;> decide
  have hsq : Squarefree (Nat.card p.Gal) :=
    Squarefree.squarefree_of_dvd hdvd (by decide +kernel)
  have := IsZGroup.of_squarefree hsq
  infer_instance

lemma w97_split (p q r : ℚ[X]) (h : p = q * r) (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3) :
    Group.IsSolvable p.Gal := by
  rw [h]
  exact gal_mul_isSolvable (w97_gal_le3 q hq) (w97_gal_le3 r hr)

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine w97_split _ (X ^ 2 + C 1881 * X + C 9280874)
      (X ^ 3 - C 1886 * X ^ 2 - C 5733268 * X + C 28288005272) ?_ ?_ ?_
    · simp only [map_ofNat]; ring
    · compute_degree!
    · compute_degree!
  · refine w97_split _ (X ^ 2 - C 82 * X + C 14641)
      (X ^ 3 + C 62 * X ^ 2 - C 9407 * X - C 1679616) ?_ ?_ ?_
    · simp only [map_ofNat]; ring
    · compute_degree!
    · compute_degree!
  · refine w97_split _ (X ^ 2 + C 15 * X + C 900)
      (X ^ 3 - C 25 * X ^ 2 - C 500 * X + C 30000) ?_ ?_ ?_
    · simp only [map_ofNat]; ring
    · compute_degree!
    · compute_degree!
