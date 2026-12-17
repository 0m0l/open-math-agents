import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1
import Mathlib

/-!
# Proof of `ComplexityTheory.P_eq_BPP.R5.H2.R1.H1`

We prove the finite union bound underlying Adleman's theorem (`BPP ⊆ P/poly`): if a randomized
decider `R` for a decision problem `L` has error probability at most `2 ^ -(x.length + 2)` on
every input `x`, then for every input length `n`, at least `3 / 4` of all random strings
`r : Fin (p.eval n) → Bool` simultaneously decide `L` correctly on all `2 ^ n` inputs of length `n`.

For each `y : Fin n → Bool`, the complement `BadY y` of the accepting random strings has cardinality
satisfying `2 ^ (n + 2) * (BadY y).card ≤ 2 ^ (p.eval n)`. Summing over all `2 ^ n` inputs `y` via
`Finset.card_biUnion_le` yields `4 * Bad.card ≤ 2 ^ (p.eval n)`, whence
`3 * 2 ^ (p.eval n) ≤ 4 * Good.card`.
-/

namespace PEqBPPAdlemanUnionBound

private lemma card_filter_add_not {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (P a)⟩
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact ha2 ha1

private lemma union_bound_adleman :
    OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H1 := by
  intro L p R hacc n
  set m : ℕ := p.eval n
  let U : Finset (Fin m → Bool) := Finset.univ
  have hU_card : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp
  let GoodY : (Fin n → Bool) → Finset (Fin m → Bool) := fun y =>
    U.filter fun r => R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  let BadY : (Fin n → Bool) → Finset (Fin m → Bool) := fun y =>
    U.filter fun r => ¬ R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  have hbadY : ∀ y : Fin n → Bool, 2 ^ (n + 2) * (BadY y).card ≤ 2 ^ m := by
    intro y
    have hpart : (GoodY y).card + (BadY y).card = 2 ^ m := by
      simpa [GoodY, BadY, U, hU_card] using
        card_filter_add_not (fun r : Fin m → Bool => R (List.ofFn y, List.ofFn r) = L (List.ofFn y))
    have hbound : (2 ^ (n + 2) - 1) * 2 ^ m ≤ 2 ^ (n + 2) * (GoodY y).card := by
      have hlen : (List.ofFn y).length = n := List.length_ofFn
      have h0 := hacc (List.ofFn y)
      dsimp only [GoodY, U, m]
      revert h0
      generalize List.ofFn y = x at hlen ⊢
      subst hlen
      exact id
    have hsub : (2 ^ (n + 2) - 1) * 2 ^ m + 2 ^ m = 2 ^ (n + 2) * 2 ^ m := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
    have hmul : 2 ^ (n + 2) * (GoodY y).card + 2 ^ (n + 2) * (BadY y).card = 2 ^ (n + 2) * 2 ^ m := by
      rw [← mul_add, hpart]
    omega
  let Good : Finset (Fin m → Bool) :=
    U.filter fun r => ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  let Bad : Finset (Fin m → Bool) :=
    U.filter fun r => ¬ ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  have hGoodBad : Good.card + Bad.card = 2 ^ m := by
    simpa [Good, Bad, U, hU_card] using
      card_filter_add_not (fun r : Fin m → Bool =>
        ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y))
  have hBad_sub : Bad ⊆ Finset.univ.biUnion BadY := by
    intro r hr
    simp only [Bad, U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hr
    obtain ⟨y, hy⟩ := hr
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, by simp [BadY, U, hy]⟩
  have hBad_le : Bad.card ≤ ∑ y : Fin n → Bool, (BadY y).card :=
    (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
  have hmul_bad : 2 ^ (n + 2) * Bad.card ≤ 2 ^ n * 2 ^ m := by
    calc
      2 ^ (n + 2) * Bad.card
          ≤ 2 ^ (n + 2) * ∑ y : Fin n → Bool, (BadY y).card := Nat.mul_le_mul_left _ hBad_le
      _ = ∑ y : Fin n → Bool, 2 ^ (n + 2) * (BadY y).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _y : Fin n → Bool, 2 ^ m := Finset.sum_le_sum fun y _ => hbadY y
      _ = 2 ^ n * 2 ^ m := by simp
  have h4bad : 4 * Bad.card ≤ 2 ^ m := by
    have hpow : 2 ^ (n + 2) * Bad.card = 2 ^ n * (4 * Bad.card) := by
      rw [pow_add]
      ring
    rw [hpow] at hmul_bad
    exact Nat.le_of_mul_le_mul_left hmul_bad (by positivity)
  change 3 * 2 ^ m ≤ 4 * Good.card
  omega

end PEqBPPAdlemanUnionBound

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H1 :=
  PEqBPPAdlemanUnionBound.union_bound_adleman
