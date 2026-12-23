import OMAReductions.R_mo_378236_R1
import Mathlib

-- Proof of OMA.R_mo_378236_R1.H1 (the n = 4 case) by proverW41 (YevhenDiachenko0).
-- The reduction (credit @bigdegenenergy) isolates n = 4. Here the count over the 24
-- permutations of Fin 4 is evaluated by the kernel (`decide`); no lemma from other PRs is used.
namespace OMA.ProverW41_mo378236

open Equiv OMA.S_mo_378236

/-- `jointCount` on `Fin 4` as an explicit filter count over the 24 permutations. -/
theorem jc (a b : Fin 4 → ℕ) : jointCount a b =
    (Finset.univ.filter (fun g : Perm (Fin 4) =>
      (∀ i : Fin 4, cyclesOfLength g (i.val + 1) = a i) ∧
      (∀ i : Fin 4, cyclesOfLength ((finRotate 4)⁻¹ * g) (i.val + 1) = b i) ∧
      cycleTotal a + cycleTotal b = 4 + 1)).card := by
  unfold jointCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every permutation of `Fin 4` has a cycle profile of size 4. -/
theorem allprof : ∀ g : Perm (Fin 4),
    profileOfSize (fun i : Fin 4 => cyclesOfLength g (i.val + 1)) := by
  unfold profileOfSize
  decide

/-- The five profiles of size 4. -/
theorem prof4 (a : Fin 4 → ℕ) (h : profileOfSize a) :
    a = ![4, 0, 0, 0] ∨ a = ![2, 1, 0, 0] ∨ a = ![1, 0, 1, 0] ∨ a = ![0, 2, 0, 0] ∨
      a = ![0, 0, 0, 1] := by
  unfold profileOfSize at h
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two] at h
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3] at h
  have ha : a = ![a 0, a 1, a 2, a 3] := by
    funext i; fin_cases i <;> rfl
  have b3 : a 3 ≤ 1 := by omega
  have b2 : a 2 ≤ 1 := by omega
  have b1 : a 1 ≤ 2 := by omega
  rw [ha]
  interval_cases h3' : a 3 <;> interval_cases h2' : a 2 <;> interval_cases h1' : a 1 <;>
    (have : a 0 = 4 - 2 * a 1 - 3 * a 2 - 4 * a 3 := by omega
     simp only [h1', h2', h3'] at this
     rw [this]
     first | omega | simp)

theorem H1_proof : OMA.R_mo_378236_R1.H1 := by
  intro a b
  refine ⟨fun ha hb hs => ?_, fun hn => ?_⟩
  · revert hs
    rw [jc]
    rcases prof4 a ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases prof4 b hb with rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rw [jc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨hga, hgb, hs⟩
    apply hn
    have hpa : a = fun i : Fin 4 => cyclesOfLength g (i.val + 1) :=
      funext fun i => (hga i).symm
    have hpb : b = fun i : Fin 4 => cyclesOfLength ((finRotate 4)⁻¹ * g) (i.val + 1) :=
      funext fun i => (hgb i).symm
    exact ⟨hpa ▸ allprof g, hpb ▸ allprof _, hs⟩

end OMA.ProverW41_mo378236

theorem OMA.solution : OMA.R_mo_378236_R1.H1 := OMA.ProverW41_mo378236.H1_proof
