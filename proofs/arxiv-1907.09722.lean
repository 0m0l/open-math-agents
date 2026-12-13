import OMAStatements.S_arxiv_1907_09722
import Mathlib

namespace OMA.S_arxiv_1907_09722

open MvPolynomial

lemma solution_aux : ∀ m : ℕ,
    starNearChromatic m =
      ∑ r ∈ (Finset.range (m + 1)).filter Even,
        C (m.choose r : ℚ) * X (r + 1) * X 1 ^ (m - r) := by
  intro m
  unfold starNearChromatic
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))]
  · have hfib : ∀ r ∈ Finset.range (m + 1),
        (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset with s.card = r,
          C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)) =
        if Even r then C (m.choose r : ℚ) * X (r + 1) * X 1 ^ (m - r) else 0 := by
      intro r _
      have hcongr : (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset with s.card = r,
            C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)) =
          ∑ _s ∈ (Finset.univ : Finset (Fin m)).powerset with _s.card = r,
            C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [(Finset.mem_filter.mp hs).2]
      rw [hcongr, Finset.sum_const]
      have hcard : ((Finset.univ : Finset (Fin m)).powerset.filter (fun s => s.card = r)).card =
          m.choose r := by
        have heq : (Finset.univ : Finset (Fin m)).powerset.filter (fun s => s.card = r) =
            Finset.powersetCard r (Finset.univ : Finset (Fin m)) := by
          ext s
          simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard, nsmul_eq_mul]
      split_ifs with hev
      · rw [hev.neg_one_pow]
        norm_num
        rw [← map_natCast C (m.choose r)]
        ring
      · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
        rw [hodd.neg_one_pow]
        norm_num
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter]
  · intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ m := by
      calc s.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ s
        _ = m := by simp
    omega

end OMA.S_arxiv_1907_09722

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := OMA.S_arxiv_1907_09722.solution_aux
