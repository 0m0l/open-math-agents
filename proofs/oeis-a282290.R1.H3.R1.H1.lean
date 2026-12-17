import OMAReductions.R_oeis_a282290_R1_H3_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Credit: @csjune
namespace OMA.R_oeis_a282290_R1_H3_R1

open OMA.S_oeis_a282290

private theorem even_power (p j : ℕ) (h : p ≡ 3 [MOD 4]) : p ^ (2 * j) ≡ 1 [MOD 4] := by
  have hs : p ^ 2 ≡ 1 [MOD 4] := (h.pow 2).trans (by decide)
  simpa only [pow_mul, one_pow] using hs.pow j

private theorem odd_power (p j : ℕ) (h : p ≡ 3 [MOD 4]) : p ^ (2 * j + 3) ≡ 3 [MOD 4] := by
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ]
  simpa only [one_mul] using (even_power p (j + 1) h).mul h

private theorem proper_power (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    IsProperPrimePow (p ^ e) :=
  ⟨(isPrimePow_nat_iff _).mpr ⟨p, e, hp, by omega, rfl⟩, Nat.Prime.not_prime_pow he⟩

private theorem dyadic_div (k : ℕ) : 4 ∣ 2 ^ (k + 2) :=
  pow_dvd_pow 2 (by omega : 2 ≤ k + 2)

private theorem classify_shifts : H1 := by
  intro u
  constructor
  · rintro ⟨⟨hpow, hnp⟩, hbad⟩
    obtain ⟨p, e, hp, epos, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have enot : e ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
    by_cases htwo : p = 2
    · subst p
      exact Or.inl ⟨e - 2, by rw [Nat.sub_add_cancel (by omega : 2 ≤ e)]⟩
    have oddp := hp.mod_two_eq_one_iff_ne_two.mpr htwo
    have hthree : p % 4 = 3 := by
      by_contra h
      have hone : p ≡ 1 [MOD 4] := by change p % 4 = 1; omega
      apply hbad
      change p ^ e ≡ 1 [MOD 4]
      simpa only [one_pow] using hone.pow e
    have heodd : e % 2 = 1 := by
      by_contra h
      have hshape : e = 2 * (e / 2) := by omega
      have he := even_power p (e / 2) hthree
      rw [← hshape] at he
      exact hbad he
    refine Or.inr ⟨p, (e - 3) / 2, hp, hthree, ?_⟩
    congr 1
    omega
  · rintro (⟨k, rfl⟩ | ⟨p, j, hp, hthree, rfl⟩)
    · exact ⟨proper_power 2 _ Nat.prime_two (by omega), by
        have := Nat.mod_eq_zero_of_dvd (dyadic_div k)
        omega⟩
    · refine ⟨proper_power p _ hp (by omega), ?_⟩
      have he : p ^ (2 * j + 3) % 4 = 3 := odd_power p j hthree
      omega

end OMA.R_oeis_a282290_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a282290_R1_H3_R1.H1 :=
  OMA.R_oeis_a282290_R1_H3_R1.classify_shifts
