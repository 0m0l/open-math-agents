import OMAStatements.S_mo_118135

open Finset OMA.S_mo_118135

namespace CountingFlats

def omitted {n : ℕ} (H : Finset (Finset (V n))) := univ \ H.biUnion id

lemma avoidFamily (n d m : ℕ) (D : Finset (V n)) :
    ((flats n d).powersetCard m).filter (fun H => D ⊆ omitted H) =
      (avoid n d D).powersetCard m := by
  classical
  ext H
  simp only [mem_filter, mem_powersetCard, avoid, omitted, subset_iff, mem_sdiff,
    mem_univ, true_and, mem_biUnion, id_eq, disjoint_left]
  grind

lemma countAvoid (n d m : ℕ) (D : Finset (V n)) :
    ((avoid n d D).card.choose m : ℤ) =
    ∑ H ∈ (flats n d).powersetCard m, if D ⊆ omitted H then 1 else 0 := by
  classical
  rw [← card_powersetCard, ← avoidFamily, sum_boole]

lemma kernelSum {α : Type*} [Fintype α] [DecidableEq α] (B U : Finset α) :
    (∑ C ∈ (univ \ B).powerset, if B ∪ C ⊆ U then (-1 : ℤ)^C.card else 0) =
      if U = B then 1 else 0 := by
  classical
  by_cases hb : B ⊆ U
  · simp only [union_subset_iff, hb, true_and]
    rw [← sum_filter]
    have sets : ((univ \ B).powerset.filter fun C => C ⊆ U) = (U \ B).powerset := by
      ext C
      simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff, mem_univ, true_and]
      grind
    rw [sets, sum_powerset_neg_one_pow_card]
    have e : U \ B = ∅ ↔ U = B := sdiff_eq_empty_iff_subset.trans ⟨fun h => Finset.Subset.antisymm h hb, fun h => h ▸ Subset.rfl⟩
    simp only [e]
  · have ne : U ≠ B := fun h => hb (by rw [h])
    simp [union_subset_iff, hb, ne]

lemma formula (n d m : ℕ) (B : Finset (V n)) :
    exactCount n d m B = ((((flats n d).powersetCard m).filter fun H => omitted H = B).card : ℤ) := by
  classical
  unfold exactCount
  simp_rw [countAvoid, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp_rw [kernelSum]
  rw [sum_boole]

end CountingFlats

open CountingFlats

theorem OMA.solution : type_of% @OMA.S_mo_118135.main := by
  classical
  intro n d k m _ _
  simp_rw [formula, Int.natCast_pos, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨H, hf, hm, hk⟩
    exact ⟨omitted H, hk, H, ⟨hf, hm⟩, rfl⟩
  · rintro ⟨B, hk, H, ⟨hf, hm⟩, he⟩
    exact ⟨H, hf, hm, (congrArg Finset.card he).trans hk⟩
