import OMAStatements.S_mo_457659
import Mathlib

open OMA.S_mo_457659

namespace LocalizationProof

lemma inclusion (p : ℕ) (hp : p.Prime) :
    Function.Injective (locAtPrime p hp).subtype ∧
    ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ x : locAtPrime p hp, (x : ℚ) = (m : ℚ) * r := by
  refine ⟨fun _ _ h => Subtype.ext h, fun r => ⟨r.den, r.den_pos, ⟨r.num, ?_⟩, r.den_mul_eq_num.symm⟩⟩
  change ¬ p ∣ (r.num : ℚ).den
  simpa using hp.not_dvd_one

lemma vanish {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (f : locAtPrime p hp →+ locAtPrime q hq) (x : locAtPrime p hp) : f x = 0 := by
  let a : ℚ := f x
  let N := q ^ a.num.natAbs
  have hN : 0 < N := pow_pos hq.pos _
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : (x : ℚ) * Rat.divInt 1 N ∈ locAtPrime p hp := by
    change ¬ p ∣ ((x : ℚ) * Rat.divInt 1 N).den
    intro h
    rcases hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd _ _)) with hx | hd
    · exact x.property hx
    · have hd' : (Rat.divInt 1 N).den ∣ N := by
        exact_mod_cast Rat.den_dvd 1 (N : ℤ)
      exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hne).pow_right _) (hd.trans hd')
  let y : locAtPrime p hp := ⟨_, hm⟩
  have hy : N • y = x := by
    apply Subtype.ext
    change N • ((x : ℚ) * Rat.divInt 1 N) = (x : ℚ)
    rw [nsmul_eq_mul, Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast]
    field_simp
  let b : ℚ := f y
  have he : a = (N : ℚ) * b := by
    rw [← nsmul_eq_mul]
    change (f x : ℚ) = ((N • f y : locAtPrime q hq) : ℚ)
    rw [← map_nsmul, hy]
  have hi : a.num * (b.den : ℤ) = (N : ℤ) * (b.num * (a.den : ℤ)) := by
    suffices (a.num : ℚ) * b.den = (N : ℚ) * (b.num * (a.den : ℚ)) by
      exact_mod_cast this
    rw [← a.mul_den_eq_num, ← b.mul_den_eq_num, he]
    ring
  have hd : N ∣ a.num.natAbs * b.den := by
    refine ⟨(b.num * (a.den : ℤ)).natAbs, ?_⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hi
  have hc : Nat.Coprime N b.den :=
    (hq.coprime_iff_not_dvd.mpr (f y).property).pow_left _
  apply Subtype.ext
  change a = 0
  by_contra ha
  have hpos := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)
  exact (show a.num.natAbs < N from Nat.lt_pow_self hq.one_lt).not_ge
    (Nat.le_of_dvd hpos (hc.dvd_of_dvd_mul_right hd))

end LocalizationProof

theorem OMA.solution : type_of% @OMA.S_mo_457659.main := by
  intro p q hp hq hne
  exact ⟨LocalizationProof.inclusion p hp, LocalizationProof.inclusion q hq,
    LocalizationProof.vanish hp hq hne, LocalizationProof.vanish hq hp hne.symm⟩
