import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-!
# Shorter proof of `Erdos396.erdos_396.R4.H2.R2.H2.R1.H1`
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H1 := by
  intro k B Y T hB M
  have hM : k + 2 ≤ M := by
    calc k + 2 ≤ B := hB
      _ ≤ B.factorial := Nat.self_le_factorial B
      _ ≤ B.factorial ^ (k + 1) := Nat.le_self_pow (by omega) _
  set P := (Ioc B Y).filter Nat.Prime
  let F (p i : ℕ) := (range T).filter fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i
  have hsub : ((range T).filter fun t =>
      ∃ p ∈ P, ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      P.biUnion fun p => (range (k + 1)).biUnion (F p) := by
    intro t ht
    obtain ⟨htT, p, hp, i, hi, hd⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨htT, hd⟩⟩⟩
  have hinner : ∀ p ∈ P, ((range (k + 1)).biUnion (F p)).card ≤ (k + 1) * (T / p ^ 2 + 1) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hpB : B < p := (mem_Ioc.mp hpI).1
    have hcop : Nat.Coprime (p ^ 2) M := Nat.Coprime.pow_left 2 <| hpp.coprime_iff_not_dvd.mpr fun h => by
      have := hpp.dvd_factorial.mp (hpp.dvd_of_dvd_pow h); omega
    calc ((range (k + 1)).biUnion (F p)).card
        ≤ ∑ i ∈ range (k + 1), (F p i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), (T / p ^ 2 + 1) := sum_le_sum fun i hi => by
          have hq : 0 < p ^ 2 := pow_pos hpp.pos 2
          have e (t : ℕ) (h : p ^ 2 ∣ M * (t + 1) - 1 - i) : 1 + i ≡ M * (t + 1) [MOD p ^ 2] :=
            (Nat.modEq_iff_dvd' (by nlinarith [mem_range.mp hi])).2 (by rwa [← Nat.sub_sub])
          rcases (F p i).eq_empty_or_nonempty with h | ⟨t0, ht0⟩
          · simp [h]
          · calc (F p i).card ≤ ((range T).filter (· ≡ t0 [MOD p ^ 2])).card := card_le_card fun t ht =>
                  mem_filter.2 ⟨(mem_filter.1 ht).1, Nat.ModEq.add_right_cancel' 1 <| Nat.ModEq.cancel_left_of_coprime hcop ((e t (mem_filter.1 ht).2).symm.trans (e t0 (mem_filter.1 ht0).2))⟩
              _ = T.count (· ≡ t0 [MOD p ^ 2]) := (Nat.count_eq_card_filter_range _ _).symm
              _ ≤ T / p ^ 2 + 1 := by rw [Nat.count_modEq_card _ hq]; split_ifs <;> omega
      _ = (k + 1) * (T / p ^ 2 + 1) := by rw [sum_const, card_range, smul_eq_mul]
  calc _ ≤ (P.biUnion fun p => (range (k + 1)).biUnion (F p)).card := card_le_card hsub
    _ ≤ ∑ p ∈ P, ((range (k + 1)).biUnion (F p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (k + 1) * (T / p ^ 2 + 1) := sum_le_sum hinner
    _ = (k + 1) * ∑ p ∈ P, (T / p ^ 2 + 1) := by rw [mul_sum]
