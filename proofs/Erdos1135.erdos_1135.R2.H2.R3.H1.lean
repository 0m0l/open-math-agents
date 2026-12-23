-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3

/-! Verify the 51-element exponent gap certificate for S.card in 136..187 excluding 147. -/

open Finset

private def k0List : List ℕ :=
  [216, 218, 219, 221, 222, 224, 226, 227, 229, 230, 232, 0, 235, 237, 238, 240, 241, 243, 245, 246, 248, 249, 251, 253, 254, 256, 257, 259, 260, 262, 264, 265, 267, 268, 270, 272, 273, 275, 276, 278, 279, 281, 283, 284, 286, 287, 289, 291, 292, 294, 295, 297]

private lemma gap_cert :
    (List.range 52).all (fun i =>
      let s := i + 136
      let k0 := k0List.getD i 0
      decide (s = 147 ∨ (151 ≤ k0 ∧ 2 ^ 150 * 2 ^ (k0 - 151) ≤ 3 ^ s ∧
        6145 ^ s < (2 ^ 150 * 2 ^ (k0 - 150)) * 2048 ^ s))) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R3.H1 := by
  intro k n S _hn _hS h136 h187 hne hlt hle _heq
  have hi : S.card - 136 ∈ List.range 52 := List.mem_range.mpr (by omega)
  have hcert := of_decide_eq_true (List.all_eq_true.mp gap_cert (S.card - 136) hi)
  have hsc : S.card - 136 + 136 = S.card := by omega
  rw [hsc] at hcert
  rcases hcert with h147 | ⟨hk151, hpow', hgap'⟩
  · exact hne h147
  · have hpow : 2 ^ (k0List.getD (S.card - 136) 0 - 1) ≤ 3 ^ S.card := by
      rw [← pow_add, show 150 + (k0List.getD (S.card - 136) 0 - 151) = k0List.getD (S.card - 136) 0 - 1 by omega] at hpow'
      exact hpow'
    have hgap : 6145 ^ S.card < 2 ^ (k0List.getD (S.card - 136) 0) * 2048 ^ S.card := by
      rw [← pow_add, show 150 + (k0List.getD (S.card - 136) 0 - 150) = k0List.getD (S.card - 136) 0 by omega] at hgap'
      exact hgap'
    have hlt2 : 2 ^ (k0List.getD (S.card - 136) 0 - 1) < 2 ^ k := Nat.lt_of_le_of_lt hpow hlt
    have hk0_gt : k0List.getD (S.card - 136) 0 - 1 < k := by
      by_contra hk
      have hcontra : 2 ^ k ≤ 2 ^ (k0List.getD (S.card - 136) 0 - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk0_le : k0List.getD (S.card - 136) 0 ≤ k := by omega
    have hpow2 : 2 ^ (k0List.getD (S.card - 136) 0) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk0_le
    have hmul : 2 ^ (k0List.getD (S.card - 136) 0) * 2048 ^ S.card ≤ 2 ^ k * 2048 ^ S.card :=
      Nat.mul_le_mul_right _ hpow2
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans hmul hle) hgap)
