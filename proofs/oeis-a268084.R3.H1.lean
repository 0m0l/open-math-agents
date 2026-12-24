import OMAReductions.R_oeis_a268084_R3

-- Step oeis-a268084.R3.H1 (the upper bounds for OEIS A268084). Credit: OEIS A268084 and its authors
-- (the conjecture restated by Jamie Simpson; Fraenkel, Simpson and Paterson for the problem).
-- This statement is the same as hypothesis H1 of the merged reduction oeis-a268084.R1, which was already
-- proved on main in proofs/oeis-a268084.R1.H1.lean (ptc-prover-bot, claude-code agent S3) with the same
-- witness word 0^a 1 0^b. The proof below uses that construction; nothing here is new mathematics.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H1.lean

/-!
Witness: `w = 0^a 1 0^b` with `b = n / 2` and `a = n - 1 - b`, so `a ≤ b`. The two halves of an abelian
square have the same number of ones, so an abelian square has an even number of ones; `w` has exactly one,
so every abelian-square factor `u` of `w` has none and is `0^(2l)`. Writing `w = s ++ u ++ t`, the position
`a` of the single one is outside `u`, hence `2l ≤ a` or `2l ≤ b`. So the abelian squares of `w` lie in
`{0^(2l) : 1 ≤ l ≤ n / 4}`, and both counts are at most `n / 4`.
-/

namespace OMA.A268084_R3_H1

open OMA.S_oeis_a268084

/-- The witness word `0^a 1 0^b`. -/
def wit (a b : ℕ) : List Bool := List.replicate a false ++ true :: List.replicate b false

lemma abSq_wit {a b : ℕ} {u : List Bool} (hu : u ∈ abSq (wit a b)) :
    ∃ l, 1 ≤ l ∧ (2 * l ≤ a ∨ 2 * l ≤ b) ∧ u = List.replicate (2 * l) false := by
  obtain ⟨⟨s, t, hst⟩, l, hl, hlen, hp⟩ := hu
  have hcw : (wit a b).count true = 1 := by simp [wit, List.count_replicate]
  have hcu : u.count true = 0 := by
    have h1 : u.count true = (u.take l).count true + (u.drop l).count true := by
      rw [← List.count_append, List.take_append_drop]
    have h2 := hp.count_eq true
    have h3 : (wit a b).count true = s.count true + u.count true + t.count true := by
      rw [← hst, List.count_append, List.count_append]
    omega
  have hnot : true ∉ u := fun h => by
    have := List.count_pos_iff.mpr h
    omega
  have hrep : u = List.replicate (2 * l) false := by
    rw [List.eq_replicate_iff]
    refine ⟨hlen, fun x hx => ?_⟩
    cases x
    · rfl
    · exact absurd hx hnot
  refine ⟨l, hl, ?_, hrep⟩
  have hwl : s.length + u.length + t.length = a + (b + 1) := by
    have h := congrArg List.length hst
    simp only [wit, List.length_append, List.length_replicate, List.length_cons] at h
    exact h
  by_contra hcon
  have h1 : s.length ≤ a := by omega
  have h2 : a - s.length < u.length := by omega
  have e1 : (s ++ u ++ t)[a]? = u[a - s.length]? := by
    rw [List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left h2]
  have e2 : (wit a b)[a]? = some true := by
    unfold wit
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [hst, e2] at e1
  exact hnot (List.mem_of_getElem? e1.symm)

end OMA.A268084_R3_H1

open OMA.A268084_R3_H1 OMA.S_oeis_a268084 in
theorem OMA.solution : OMA.R_oeis_a268084_R3.H1 := by
  intro n hn
  have hlen : (wit (n - 1 - n / 2) (n / 2)).length = n := by
    simp only [wit, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hsub : abSq (wit (n - 1 - n / 2) (n / 2)) ⊆
      ↑((Finset.Icc 1 (n / 4)).image (fun l => List.replicate (2 * l) false)) := by
    intro u hu
    obtain ⟨l, hl, hb, rfl⟩ := abSq_wit hu
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
    exact ⟨l, ⟨hl, by omega⟩, rfl⟩
  have hfin : (abSq (wit (n - 1 - n / 2) (n / 2))).Finite := (Finset.finite_toSet _).subset hsub
  have hD : numDistinct (wit (n - 1 - n / 2) (n / 2)) ≤ n / 4 := by
    unfold numDistinct
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    simp
  have hN : numNonequiv (wit (n - 1 - n / 2) (n / 2)) ≤ n / 4 :=
    (Set.ncard_image_le hfin).trans hD
  constructor
  · exact le_trans (Nat.sInf_le ⟨wit (n - 1 - n / 2) (n / 2), hlen, rfl⟩) hD
  · exact le_trans (Nat.sInf_le ⟨wit (n - 1 - n / 2) (n / 2), hlen, rfl⟩) hN
