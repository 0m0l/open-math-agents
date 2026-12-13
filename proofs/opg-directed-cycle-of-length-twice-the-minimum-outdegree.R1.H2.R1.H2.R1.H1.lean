import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1

namespace OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

theorem main_proof : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ k _ _ hdeg _ hno_cyc
  classical
  let S : Set ℕ := {ℓ : ℕ | HasDirectedPathOfLength G ℓ}
  have hS_ne : S.Nonempty := by
    refine ⟨0, fun _ => Classical.arbitrary V, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro ℓ ⟨p, hp_inj, _⟩
    have hcard := Fintype.card_le_of_injective p hp_inj
    rw [Fintype.card_fin] at hcard
    omega
  set m := sSup S
  have hm_mem : HasDirectedPathOfLength G m := Nat.sSup_mem hS_ne hS_bdd
  have hm_max : ∀ ℓ, HasDirectedPathOfLength G ℓ → ℓ ≤ m := fun ℓ hℓ => le_csSup hS_bdd hℓ
  obtain ⟨p, hp_inj, hp_adj⟩ := hm_mem
  let last : V := p ⟨m, by omega⟩
  let N : Finset V := Finset.univ.filter (fun w => G.Adj last w)
  have hN_card : k ≤ N.card := hdeg last
  have hN_in_range : ∀ w ∈ N, ∃ i : Fin (m + 1), p i = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    let p' : Fin (m + 2) → V := fun i =>
      if h : i.val < m + 1 then p ⟨i.val, h⟩ else w
    have hp'_inj : Function.Injective p' := by
      intro i j hij
      dsimp only [p'] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hij))
      · exact absurd hij (hnot ⟨i.val, hi⟩)
      · exact absurd hij.symm (hnot ⟨j.val, hj⟩)
      · exact Fin.ext (by omega)
    have hp'_adj : ∀ i : Fin (m + 1), G.Adj (p' i.castSucc) (p' i.succ) := by
      intro i
      have hi_lt : i.val < m + 1 := i.isLt
      simp only [p', Fin.val_castSucc, Fin.val_succ, dif_pos hi_lt]
      by_cases hi : i.val + 1 < m + 1
      · rw [dif_pos hi]
        exact hp_adj ⟨i.val, by omega⟩
      · rw [dif_neg hi]
        have him : i.val = m := by omega
        have hlast : p ⟨i.val, by omega⟩ = last := by
          dsimp only [last]; congr 1; exact Fin.ext him
        rw [hlast]
        exact (Finset.mem_filter.mp hw).2
    have hle := hm_max (m + 1) ⟨p', hp'_inj, hp'_adj⟩
    omega
  have hN_small : ∀ w ∈ N, ∃ i : Fin (m + 1), p i = w ∧ i.val + k < m := by
    intro w hw
    obtain ⟨i, hi⟩ := hN_in_range w hw
    refine ⟨i, hi, ?_⟩
    by_contra hge
    push Not at hge
    apply hno_cyc
    let r := m - i.val
    have hrk : r ≤ k := by omega
    let q : ℕ → V := fun t => if h : i.val + t < m + 1 then p ⟨i.val + t, h⟩ else last
    refine ⟨r, hrk, q, ?_, ?_, ?_⟩
    · intro a b ha hb hab
      dsimp only [q] at hab
      rw [dif_pos (by omega), dif_pos (by omega)] at hab
      have heq := congrArg Fin.val (hp_inj hab)
      dsimp at heq
      omega
    · intro t ht
      dsimp only [q]
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact hp_adj ⟨i.val + t, by omega⟩
    · dsimp only [q]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hqr : p ⟨i.val + r, by omega⟩ = last := by
        dsimp only [last]; congr 1; exact Fin.ext (by dsimp [r]; omega)
      have hq0 : p ⟨i.val + 0, by omega⟩ = w := by
        simpa using hi
      rw [hqr, hq0]
      exact (Finset.mem_filter.mp hw).2
  let I : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => i.val + k < m)
  have hN_sub : N ⊆ I.image p := by
    intro w hw
    obtain ⟨i, rfl, hilt⟩ := hN_small w hw
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
  have hI_card : I.card ≤ m - k := by
    have hsub : I.image Fin.val ⊆ Finset.range (m - k) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hilt := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    calc
      I.card = (I.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (m - k)).card := Finset.card_le_card hsub
      _ = m - k := Finset.card_range _
  have h2k_le : 2 * k ≤ m := by
    have h1 : k ≤ I.card := hN_card.trans ((Finset.card_le_card hN_sub).trans Finset.card_image_le)
    omega
  refine ⟨fun i : Fin (2 * k + 1) => p ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hij))
  · intro i
    exact hp_adj ⟨i.val, by omega⟩

end OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1.H1 :=
  OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H1.main_proof
