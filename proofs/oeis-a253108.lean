import OMAStatements.S_oeis_a253108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  unfold OMA.S_oeis_a253108.P at hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, k = 5 * q + 3 := ⟨k / 5, by omega⟩
    have hd : 5 ∣ 4 * (5 * q + 3) ^ 3 + 14 * (5 * q + 3) ^ 2 + 20 * (5 * q + 3) + 11 :=
      ⟨100 * q ^ 3 + 250 * q ^ 2 + 212 * q + 61, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h1
    · omega
    · nlinarith
  · obtain ⟨q, rfl⟩ : ∃ q, k = 7 * q + 1 := ⟨k / 7, by omega⟩
    have hd : 7 ∣ 4 * (7 * q + 1) ^ 3 + 14 * (7 * q + 1) ^ 2 + 20 * (7 * q + 1) + 11 :=
      ⟨196 * q ^ 3 + 182 * q ^ 2 + 60 * q + 7, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 7 hd with h1 | h1
    · omega
    · nlinarith
  · obtain ⟨q, rfl⟩ : ∃ q, k = 11 * q := ⟨k / 11, by omega⟩
    have hd : 11 ∣ 4 * (11 * q) ^ 3 + 14 * (11 * q) ^ 2 + 20 * (11 * q) + 11 :=
      ⟨484 * q ^ 3 + 154 * q ^ 2 + 20 * q + 1, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 11 hd with h1 | h1
    · omega
    · have hq : 1 ≤ q := by omega
      nlinarith
