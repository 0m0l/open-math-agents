import OMAStatements.S_mo_461143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461143.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ a b d₁ d₂ c x y
    refine ⟨⟨by ring, by ring⟩, fun hc ↦ ?_⟩
    have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
    constructor
    · intro h; linear_combination c ^ 6 * h
    · intro h
      have : c ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b)) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc6)
  · intro n hn
    have hnat : ∀ m : ℕ, m ≠ 0 → ∃ d s : ℕ, m = d * s ^ 2 ∧ s ≠ 0 ∧ Squarefree d := by
      intro m
      induction m using Nat.strongRecOn with
      | _ m ih =>
        intro hm
        by_cases hsf : Squarefree m
        · exact ⟨m, 1, by simp, one_ne_zero, hsf⟩
        · rw [Nat.squarefree_iff_prime_squarefree] at hsf
          push Not at hsf
          obtain ⟨p, hp, hd⟩ := hsf
          obtain ⟨k, hk⟩ := hd
          have hk0 : k ≠ 0 := fun h0 ↦ hm (by rw [hk, h0, mul_zero])
          have hlt : k < m := by
            rw [hk]; have hp2 : 4 ≤ p * p := by nlinarith [hp.two_le]
            nlinarith [Nat.pos_of_ne_zero hk0]
          obtain ⟨d, s, hkd, hs0, hdsf⟩ := ih k hlt hk0
          exact ⟨d, p * s, by rw [hk, hkd]; ring, Nat.mul_ne_zero hp.ne_zero hs0, hdsf⟩
    obtain ⟨d, s, hds, hs0, hdsf⟩ := hnat n.natAbs (Int.natAbs_ne_zero.mpr hn)
    have hdsfZ : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hdsf
    rcases Int.natAbs_eq n with hpos | hneg
    · refine ⟨(d : ℤ), (s : ℤ), ?_, by exact_mod_cast hs0, hdsfZ⟩
      rw [hpos]; exact_mod_cast hds
    · refine ⟨-(d : ℤ), (s : ℤ), ?_, by exact_mod_cast hs0, ?_⟩
      · rw [hneg]; have : (n.natAbs : ℤ) = (d : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast hds
        linarith
      · intro x hx; exact hdsfZ x (dvd_neg.mp hx)
  · intro d
    exact ⟨fun h x hx ↦ h x (dvd_neg.mpr hx), fun h x hx ↦ h x (dvd_neg.mp hx)⟩
