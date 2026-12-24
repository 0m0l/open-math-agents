import OMAStatements.S_oeis_a120334

namespace OMA.R_oeis_a120334_R1

def H1 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p.Prime →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p

def H2 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p.Prime →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p →
    OMA.S_oeis_a120334.IsNearPower p

def H3 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p.Prime →
    OMA.S_oeis_a120334.WagstaffExp p →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p

section Helpers

open OMA.S_oeis_a120334

private lemma three_dvd_two_pow_add_one {p : ℕ} (hp : Odd p) : 3 ∣ 2 ^ p + 1 := by
  rcases hp with ⟨m, rfl⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
      ring
    rcases ih with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hne
      · simp at hq
      · omega
    refine ⟨4 * q - 1, ?_⟩
    rw [hpow]
    have h4 : 4 * (2 ^ (2 * m + 1) + 1) = 4 * (3 * q) := congrArg (4 * ·) hq
    omega

private lemma not_isNearPower_11 : ¬ IsNearPower 11 := by
  rintro ⟨k, hk, h⟩
  by_cases hge4 : 4 ≤ k
  · have h2 : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge4
    have h4 : 256 ≤ 4 ^ k := by
      calc 256 = 4 ^ 4 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hge4
    omega
  · interval_cases k <;> omega

private lemma not_mersenne_11 : ¬ MersenneExp 11 := by
  unfold MersenneExp
  intro h
  have hd : 23 ∣ 2 ^ 11 - 1 := ⟨89, by norm_num⟩
  rcases h.eq_one_or_self_of_dvd 23 hd with h1 | h2 <;> omega

private lemma small_cases {p : ℕ} (hodd : Odd p) (hp : p.Prime) (hlt : p < 17) :
    (IsNearPower p ∧ MersenneExp p → WagstaffExp p) ∧
    (MersenneExp p ∧ WagstaffExp p → IsNearPower p) ∧
    (WagstaffExp p ∧ IsNearPower p → MersenneExp p) := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · refine ⟨fun _ => ?_, fun _ => ⟨1, by omega, Or.inl (by norm_num)⟩, fun _ => ?_⟩
    · unfold WagstaffExp; norm_num
    · unfold MersenneExp; norm_num
  · exfalso; exact absurd hp (by decide)
  · refine ⟨fun _ => ?_, fun _ => ⟨2, by omega, Or.inl (by norm_num)⟩, fun _ => ?_⟩
    · unfold WagstaffExp; norm_num
    · unfold MersenneExp; norm_num
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · refine ⟨fun _ => ?_, fun _ => ⟨3, by omega, Or.inr (Or.inl (by norm_num))⟩, fun _ => ?_⟩
    · unfold WagstaffExp; norm_num
    · unfold MersenneExp; norm_num
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · exfalso; exact absurd hp (by decide)
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · exact ⟨fun h => (not_mersenne_11 h.2).elim,
      fun h => (not_mersenne_11 h.1).elim,
      fun h => (not_isNearPower_11 h.2).elim⟩
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · refine ⟨fun _ => ?_, fun _ => ⟨2, by omega, Or.inr (Or.inr (Or.inr (by norm_num)))⟩, fun _ => ?_⟩
    · unfold WagstaffExp; norm_num
    · unfold MersenneExp; norm_num
  · exfalso; rcases hodd with ⟨m, hm⟩; omega
  · exfalso; exact absurd hp (by decide)
  · exfalso; rcases hodd with ⟨m, hm⟩; omega

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a120334.main := by
  intro h1 h2 h3 p hodd hp
  have _ := @three_dvd_two_pow_add_one
  by_cases hlt : p < 17
  · exact small_cases hodd hp hlt
  · have hge : 17 ≤ p := by omega
    exact ⟨fun ⟨a, b⟩ => h1 p hge hp a b,
      fun ⟨a, b⟩ => h2 p hge hp a b,
      fun ⟨a, b⟩ => h3 p hge hp a b⟩

end OMA.R_oeis_a120334_R1
