import OMAStatements.S_mo_136417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136417.main := by
  intro G _ _
  constructor
  · rintro ⟨hnt, hsub⟩
    have h1 : Nat.card G ≠ 1 := by
      have := (Finite.one_lt_card_iff_nontrivial (α := G)).2 hnt
      omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hg
      exact hp.one_lt.ne hg
    have htop : Subgroup.zpowers g = ⊤ := by
      rcases hsub (Subgroup.zpowers g) with h | h
      · exact absurd (Subgroup.zpowers_eq_bot.1 h) hg1
      · exact h
    have hcard : Nat.card G = p := by
      rw [← hg, ← Nat.card_zpowers, htop, Subgroup.card_top]
    refine ⟨p, hp, ⟨mulEquivOfPrimeCardEq hcard ?_⟩⟩
    simp
  · rintro ⟨p, hp, ⟨e⟩⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hcard : Nat.card G = p := by
      rw [Nat.card_congr e.toEquiv]; simp
    haveI : Fact (Nat.card G).Prime := ⟨hcard ▸ hp⟩
    refine ⟨?_, fun H => H.eq_bot_or_eq_top_of_prime_card⟩
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact hp.one_lt
